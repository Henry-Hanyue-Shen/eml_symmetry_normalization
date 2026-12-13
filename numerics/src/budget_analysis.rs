//! Equal-budget comparisons. All reference fronts use the algorithm-specific R0 FLOP budget.
use crate::{
    analysis::{csv, put, row, stats, Row},
    metrics,
    model::reps,
    run::{self, Checkpoint, Result, Run},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

#[derive(Clone, Copy, Debug, serde::Serialize)]
pub struct HwFlopWeights {
    pub a: f64,
    pub b: f64,
}
impl Default for HwFlopWeights {
    fn default() -> Self {
        Self { a: 0.758, b: 22.86 }
    }
}
impl HwFlopWeights {
    fn validate(self) -> Result<()> {
        if !self.a.is_finite()
            || !self.b.is_finite()
            || self.a < 0.
            || self.b < 0.
            || (self.a == 0. && self.b == 0.)
        {
            return Err(
                "hardware FLOP weights must be finite, nonnegative, and not both zero".into(),
            );
        }
        Ok(())
    }
}
impl std::str::FromStr for HwFlopWeights {
    type Err = Box<dyn std::error::Error + Send + Sync>;
    fn from_str(s: &str) -> Result<Self> {
        let (a, b) = s.split_once(',').ok_or("expected --hw-flop-weights A,B")?;
        let weights = Self {
            a: a.trim().parse()?,
            b: b.trim().parse()?,
        };
        weights.validate()?;
        Ok(weights)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Measure {
    Flops,
    EmlCalls,
    CpuSeconds,
    HwFlops,
}
impl Measure {
    pub const ALL: [Self; 4] = [Self::Flops, Self::EmlCalls, Self::CpuSeconds, Self::HwFlops];
    pub fn name(self) -> &'static str {
        match self {
            Self::Flops => "flops",
            Self::EmlCalls => "eml_calls",
            Self::CpuSeconds => "cpu_seconds",
            Self::HwFlops => "hw_flops",
        }
    }
    pub fn value(self, c: &Checkpoint, weights: HwFlopWeights) -> f64 {
        match self {
            Self::Flops => c.budget.flops as f64,
            Self::EmlCalls => c.budget.eml_calls as f64,
            Self::CpuSeconds => c.cpu_seconds,
            Self::HwFlops => {
                weights.a * (c.budget.flops - c.budget.elem_calls) as f64
                    + weights.b * c.budget.elem_calls as f64
            }
        }
    }
}
/// No interpolation, extrapolation, or historical union of fronts.
pub fn checkpoint_at(
    run: &Run,
    measure: Measure,
    budget: f64,
    weights: HwFlopWeights,
) -> Option<usize> {
    run.checkpoints
        .iter()
        .rposition(|c| measure.value(c, weights) <= budget)
}
fn at_generation(run: &Run, generation: usize) -> Result<&Checkpoint> {
    run.checkpoints
        .iter()
        .find(|c| c.generation == generation)
        .ok_or_else(|| {
            format!(
                "{} has no generation {generation} checkpoint",
                run.config.filename()
            )
            .into()
        })
}
fn median(v: &[f64]) -> f64 {
    metrics::quartiles(v)[1]
}
fn setting(model: &str, problem: &str, alg: &str, rep: &str) -> Row {
    row(&[
        ("model", model.into()),
        ("problem", problem.into()),
        ("alg", alg.into()),
        ("rep", rep.into()),
    ])
}
fn score(
    run: &Run,
    scores: &[(f64, f64)],
    measure: Measure,
    budget: f64,
    weights: HwFlopWeights,
) -> (f64, f64) {
    checkpoint_at(run, measure, budget, weights)
        .map(|i| scores[i])
        .unwrap_or((0., f64::INFINITY))
}
fn direction(a: f64, b: f64) -> &'static str {
    if a.is_nan() || b.is_nan() {
        "undefined"
    } else if a > b {
        "higher"
    } else if a < b {
        "lower"
    } else {
        "equal"
    }
}
const SUMMARY: &[&str] = &[
    "model",
    "problem",
    "alg",
    "rep",
    "measure",
    "budget_point",
    "budget",
    "anchor_generation",
    "n",
    "no_checkpoint",
    "budget_reached",
    "budget_not_reached",
    "hv_q1",
    "hv_median",
    "hv_q3",
    "igd_plus_q1",
    "igd_plus_median",
    "igd_plus_q3",
];
const COMP: &[&str] = &[
    "model",
    "problem",
    "alg",
    "rep",
    "baseline",
    "measure",
    "budget_point",
    "budget",
    "indicator",
    "n",
    "n_baseline",
    "u",
    "a12_better",
    "p_raw",
    "p_holm",
    "holm_family_size",
    "median_direction",
    "significant_direction",
];
const COST: &[&str] = &[
    "model",
    "problem",
    "alg",
    "rep",
    "n",
    "generation",
    "flops_ratio_median",
    "cpu_seconds_ratio_median",
    "eml_calls_ratio_median",
    "hw_flops_ratio_median",
    "flops_ratio_of_medians",
    "cpu_seconds_ratio_of_medians",
    "eml_calls_ratio_of_medians",
    "hw_flops_ratio_of_medians",
    "measure",
    "final_budget",
    "reach_generation",
    "reach_status",
];
const CURVE: &[&str] = &[
    "model",
    "problem",
    "alg",
    "rep",
    "measure",
    "budget",
    "n",
    "no_checkpoint",
    "budget_reached",
    "hv_q1",
    "hv_median",
    "hv_q3",
];

pub fn analyze(
    raw: &Path,
    out: &Path,
    early: usize,
    final_gen: usize,
    weights: HwFlopWeights,
) -> Result<serde_json::Value> {
    weights.validate()?;
    if early == 0 || final_gen <= early {
        return Err("require 0 < early-generation < final-generation".into());
    }
    let mut paths = fs::read_dir(raw)?
        .map(|e| e.map(|e| e.path()))
        .collect::<std::io::Result<Vec<_>>>()?;
    paths.retain(|p| p.extension().is_some_and(|e| e == "json"));
    paths.sort();
    let runs = paths
        .iter()
        .map(|p| run::read(p))
        .collect::<Result<Vec<_>>>()?;
    if runs.is_empty() {
        return Err("no run JSON files".into());
    }
    let mut ids = BTreeSet::new();
    let mut regimes = BTreeSet::new();
    let mut seeds = BTreeSet::new();
    let mut problems: BTreeMap<(String, String), Vec<usize>> = BTreeMap::new();
    for (i, r) in runs.iter().enumerate() {
        if r.schema != 2 {
            return Err("eml-budget requires instrumented schema-2 runs".into());
        }
        at_generation(r, early)?;
        at_generation(r, final_gen)?;
        let c = &r.config;
        if !ids.insert((
            c.model.clone(),
            c.problem.clone(),
            c.alg.clone(),
            c.rep.clone(),
            c.seed,
        )) {
            return Err("duplicate run identity".into());
        }
        regimes.insert((c.generations, r.source_fingerprint.clone(), r.rng.clone()));
        seeds.insert(c.seed);
        problems
            .entry((c.model.clone(), c.problem.clone()))
            .or_default()
            .push(i);
    }
    if regimes.len() != 1 {
        return Err("mixed generation budgets, source fingerprints, or RNG versions".into());
    }
    // A subset of model/problem pairs is allowed; each pair must contain the full balanced setting.
    for (model, problem) in problems.keys() {
        for alg in ["nsga2", "moead"] {
            for rep in reps(model) {
                for seed in &seeds {
                    if !ids.contains(&(
                        model.clone(),
                        problem.clone(),
                        alg.into(),
                        (*rep).into(),
                        *seed,
                    )) {
                        return Err(format!(
                            "missing run: {model} {problem} {alg} {rep} seed {seed}"
                        )
                        .into());
                    }
                }
            }
        }
    }
    // Keys: model, problem, algorithm, measure, 0=early / 1=final.
    let mut budgets = BTreeMap::new();
    for ((model, problem), group) in &problems {
        for alg in ["nsga2", "moead"] {
            let baseline: Vec<_> = group
                .iter()
                .map(|&i| &runs[i])
                .filter(|r| r.config.alg == alg && r.config.rep == "R0")
                .collect();
            for measure in Measure::ALL {
                for (point, generation) in [early, final_gen].into_iter().enumerate() {
                    let values: Vec<_> = baseline
                        .iter()
                        .map(|r| measure.value(at_generation(r, generation).unwrap(), weights))
                        .collect();
                    let b = median(&values);
                    if !b.is_finite() || b <= 0. {
                        return Err("nonpositive or nonfinite baseline budget".into());
                    }
                    budgets.insert(
                        (
                            model.clone(),
                            problem.clone(),
                            alg.to_string(),
                            measure,
                            point,
                        ),
                        b,
                    );
                }
            }
        }
    }
    let get_budget = |m: &str, p: &str, a: &str, measure, point| {
        budgets[&(m.into(), p.into(), a.into(), measure, point)]
    };
    fs::create_dir_all(out)?;
    let mut scores = vec![vec![]; runs.len()];
    let mut references = vec![];
    for ((model, problem), group) in &problems {
        let mut union = vec![];
        for &i in group {
            let r = &runs[i];
            let b = get_budget(model, problem, &r.config.alg, Measure::Flops, 1);
            if let Some(c) = checkpoint_at(r, Measure::Flops, b, weights) {
                union.extend(r.checkpoints[c].front.clone());
            }
        }
        let front = metrics::nondominated(union);
        let n_obj = runs[group[0]].n_obj;
        let ideal: Vec<_> = (0..n_obj)
            .map(|j| front.iter().map(|p| p[j]).fold(f64::INFINITY, f64::min))
            .collect();
        let nadir: Vec<_> = (0..n_obj)
            .map(|j| front.iter().map(|p| p[j]).fold(f64::NEG_INFINITY, f64::max))
            .collect();
        let scale: Vec<_> = ideal
            .iter()
            .zip(&nadir)
            .map(|(a, b)| if a == b { 1. } else { b - a })
            .collect();
        let normalized: Vec<Vec<_>> = front
            .iter()
            .map(|p| {
                p.iter()
                    .enumerate()
                    .map(|(j, v)| (v - ideal[j]) / scale[j])
                    .collect()
            })
            .collect();
        for &i in group {
            scores[i] = runs[i]
                .checkpoints
                .iter()
                .map(|c| {
                    // The empty-front rule also applies when the entire reference is empty.
                    if c.front.is_empty() {
                        (0., f64::INFINITY)
                    } else {
                        metrics::indicators(&c.front, &ideal, &scale, &normalized)
                    }
                })
                .collect();
        }
        let info = serde_json::json!({"model":model,"problem":problem,"size":front.len(),"ideal":ideal,"nadir":nadir,"scale":scale,"front":front,"empty_reference":front.is_empty()});
        run::atomic_json(
            &out.join("references")
                .join(format!("{model}_{problem}.json")),
            &info,
        )?;
        references.push(serde_json::json!({"model":model,"problem":problem,"size":front.len()}));
    }
    let mut summaries = vec![];
    let mut comparisons = vec![];
    let mut costs = vec![];
    for ((model, problem), group) in &problems {
        for alg in ["nsga2", "moead"] {
            let base: Vec<_> = group
                .iter()
                .copied()
                .filter(|&i| runs[i].config.alg == alg && runs[i].config.rep == "R0")
                .collect();
            for rep in reps(model) {
                let selected: Vec<_> = group
                    .iter()
                    .copied()
                    .filter(|&i| runs[i].config.alg == alg && runs[i].config.rep == *rep)
                    .collect();
                for measure in Measure::ALL {
                    for (point, name) in ["early", "final"].into_iter().enumerate() {
                        let b = get_budget(model, problem, alg, measure, point);
                        let values: Vec<_> = selected
                            .iter()
                            .map(|&i| score(&runs[i], &scores[i], measure, b, weights))
                            .collect();
                        let baseline: Vec<_> = base
                            .iter()
                            .map(|&i| score(&runs[i], &scores[i], measure, b, weights))
                            .collect();
                        let mut r = setting(model, problem, alg, rep);
                        put(&mut r, "measure", measure.name());
                        put(&mut r, "budget_point", name);
                        put(&mut r, "budget", b);
                        put(
                            &mut r,
                            "anchor_generation",
                            if point == 0 { early } else { final_gen },
                        );
                        put(&mut r, "n", selected.len());
                        put(
                            &mut r,
                            "no_checkpoint",
                            selected
                                .iter()
                                .filter(|&&i| {
                                    checkpoint_at(&runs[i], measure, b, weights).is_none()
                                })
                                .count(),
                        );
                        let reached = selected
                            .iter()
                            .filter(|&&i| {
                                measure.value(runs[i].checkpoints.last().unwrap(), weights) >= b
                            })
                            .count();
                        put(&mut r, "budget_reached", reached);
                        put(&mut r, "budget_not_reached", selected.len() - reached);
                        for indicator in ["hv", "igd_plus"] {
                            let pick = |v: &(f64, f64)| if indicator == "hv" { v.0 } else { v.1 };
                            let x: Vec<_> = values.iter().map(pick).collect();
                            let y: Vec<_> = baseline.iter().map(pick).collect();
                            stats(&mut r, indicator, &x, false);
                            if *rep != "R0" {
                                let mut c = setting(model, problem, alg, rep);
                                for (key, val) in [
                                    ("measure", measure.name()),
                                    ("budget_point", name),
                                    ("baseline", "R0"),
                                    ("indicator", indicator),
                                ] {
                                    put(&mut c, key, val);
                                }
                                put(&mut c, "budget", b);
                                put(&mut c, "n", x.len());
                                put(&mut c, "n_baseline", y.len());
                                let (u, p, a12) = metrics::mann_whitney(&x, &y);
                                put(&mut c, "u", u);
                                put(&mut c, "p_raw", p);
                                put(
                                    &mut c,
                                    "a12_better",
                                    if indicator == "hv" { a12 } else { 1. - a12 },
                                );
                                put(
                                    &mut c,
                                    "median_direction",
                                    direction(median(&x), median(&y)),
                                );
                                comparisons.push(c);
                            }
                        }
                        summaries.push(r);
                    }
                }
                let mut cost = setting(model, problem, alg, rep);
                put(&mut cost, "n", selected.len());
                put(&mut cost, "generation", final_gen);
                for measure in Measure::ALL {
                    let mut ratios = vec![];
                    let mut x = vec![];
                    let mut y = vec![];
                    for &i in &selected {
                        let j = *base
                            .iter()
                            .find(|&&j| runs[j].config.seed == runs[i].config.seed)
                            .unwrap();
                        let a = measure.value(at_generation(&runs[i], final_gen)?, weights);
                        let b = measure.value(at_generation(&runs[j], final_gen)?, weights);
                        ratios.push(a / b);
                        x.push(a);
                        y.push(b);
                    }
                    put(
                        &mut cost,
                        &format!("{}_ratio_median", measure.name()),
                        median(&ratios),
                    );
                    put(
                        &mut cost,
                        &format!("{}_ratio_of_medians", measure.name()),
                        median(&x) / median(&y),
                    );
                }
                for measure in Measure::ALL {
                    let mut c = cost.clone();
                    let b = get_budget(model, problem, alg, measure, 1);
                    put(&mut c, "measure", measure.name());
                    put(&mut c, "final_budget", b);
                    let reached = runs[selected[0]]
                        .checkpoints
                        .iter()
                        .enumerate()
                        .find(|(k, _)| {
                            median(
                                &selected
                                    .iter()
                                    .map(|&i| measure.value(&runs[i].checkpoints[*k], weights))
                                    .collect::<Vec<_>>(),
                            ) >= b
                        })
                        .map(|(_, c)| c.generation);
                    put(
                        &mut c,
                        "reach_generation",
                        reached
                            .map(|g| g.to_string())
                            .unwrap_or_else(|| "NaN".into()),
                    );
                    put(
                        &mut c,
                        "reach_status",
                        if reached.is_some() {
                            "reached"
                        } else {
                            "not_reached"
                        },
                    );
                    costs.push(c);
                }
            }
            if model == "poslog" && problem == "P2" {
                for measure in Measure::ALL {
                    let setting_runs: Vec<_> = group
                        .iter()
                        .copied()
                        .filter(|&i| runs[i].config.alg == alg)
                        .collect();
                    let mut grid: Vec<_> = setting_runs
                        .iter()
                        .flat_map(|&i| {
                            runs[i]
                                .checkpoints
                                .iter()
                                .map(|c| measure.value(c, weights))
                        })
                        .collect();
                    grid.extend([
                        0.,
                        get_budget(model, problem, alg, measure, 0),
                        get_budget(model, problem, alg, measure, 1),
                    ]);
                    grid.sort_by(f64::total_cmp);
                    grid.dedup();
                    let mut rows = vec![];
                    for rep in reps(model) {
                        let selected: Vec<_> = setting_runs
                            .iter()
                            .copied()
                            .filter(|&i| runs[i].config.rep == *rep)
                            .collect();
                        for &b in &grid {
                            let mut r = setting(model, problem, alg, rep);
                            put(&mut r, "measure", measure.name());
                            put(&mut r, "budget", b);
                            put(&mut r, "n", selected.len());
                            put(
                                &mut r,
                                "no_checkpoint",
                                selected
                                    .iter()
                                    .filter(|&&i| {
                                        checkpoint_at(&runs[i], measure, b, weights).is_none()
                                    })
                                    .count(),
                            );
                            put(
                                &mut r,
                                "budget_reached",
                                selected
                                    .iter()
                                    .filter(|&&i| {
                                        measure.value(runs[i].checkpoints.last().unwrap(), weights)
                                            >= b
                                    })
                                    .count(),
                            );
                            stats(
                                &mut r,
                                "hv",
                                &selected
                                    .iter()
                                    .map(|&i| score(&runs[i], &scores[i], measure, b, weights).0)
                                    .collect::<Vec<_>>(),
                                false,
                            );
                            rows.push(r);
                        }
                    }
                    csv(
                        &out.join("curves")
                            .join(format!("poslog_P2_{alg}_{}.csv", measure.name())),
                        &rows,
                        CURVE,
                    )?;
                }
            }
        }
    }
    let mut families: BTreeMap<(String, String), Vec<usize>> = BTreeMap::new();
    for (i, c) in comparisons.iter().enumerate() {
        families
            .entry((c["model"].clone(), c["measure"].clone()))
            .or_default()
            .push(i);
    }
    for ids in families.values() {
        let p: Vec<_> = ids
            .iter()
            .map(|&i| comparisons[i]["p_raw"].parse().unwrap())
            .collect();
        for (&i, adjusted) in ids.iter().zip(metrics::holm(&p)) {
            let c = &mut comparisons[i];
            put(c, "p_holm", adjusted);
            put(c, "holm_family_size", ids.len());
            let a: f64 = c["a12_better"].parse().unwrap();
            put(
                c,
                "significant_direction",
                if adjusted < 0.05 {
                    if a > 0.5 {
                        "better"
                    } else if a < 0.5 {
                        "worse"
                    } else {
                        "equal"
                    }
                } else {
                    "none"
                },
            );
        }
    }
    csv(&out.join("budget_summary.csv"), &summaries, SUMMARY)?;
    csv(&out.join("budget_comparisons.csv"), &comparisons, COMP)?;
    csv(&out.join("cost_ratios.csv"), &costs, COST)?;
    let mut counts = vec![];
    let mut md = format!("# Equal-budget search comparison\n\n{} runs; seeds {:?}; {} generations. R0 budget anchors: early generation {early}, final generation {final_gen}. Each run contributes its last checkpoint at or below the budget; missing fronts have HV 0 and IGD+ infinity. The reference for each model/problem pools fronts at each algorithm’s R0 final FLOP budget. HV clips to [0,1.1]; IGD+ uses the original normalized coordinates. Zero-range reference axes use scale 1.\n\nA12 is oriented so values above 0.5 favor the normalized representation for both indicators. Mann–Whitney tests are two-sided asymptotic with tie and continuity correction. Holm families include both budget points, both indicators and every non-R0 representation/problem/algorithm within one model and measure. Significance uses adjusted p < 0.05.\n\n",runs.len(),seeds,runs[0].config.generations);
    md += &format!("Hardware estimate: `hw_flops = {} * (flops - elem_calls) + {} * elem_calls`. All four measures share the software-FLOP reference front.\n\n", weights.a, weights.b);
    md.push_str("## Symmetry normalization counts\n\nRXYZ for poslog, RXZ for stab. Counts are across problem/algorithm settings; higher/lower/equal refer to median HV. Undefined comparisons are reported separately.\n\n| Model | Measure | Point | Settings | HV higher/lower/equal/undefined | HV A12 > .5 | IGD+ A12 > .5 | Both > .5 | Significant HV better/worse | Significant IGD+ better/worse |\n|---|---|---|---:|---|---:|---:|---:|---|---|\n");
    for model in ["poslog", "stab"] {
        for measure in Measure::ALL {
            for point in ["early", "final"] {
                let rep = if model == "poslog" { "RXYZ" } else { "RXZ" };
                let selected: Vec<_> = comparisons
                    .iter()
                    .filter(|c| {
                        c["model"] == model
                            && c["measure"] == measure.name()
                            && c["budget_point"] == point
                            && c["rep"] == rep
                    })
                    .collect();
                if selected.is_empty() {
                    continue;
                }
                let hv: Vec<_> = selected
                    .iter()
                    .copied()
                    .filter(|c| c["indicator"] == "hv")
                    .collect();
                let igd: Vec<_> = selected
                    .iter()
                    .copied()
                    .filter(|c| c["indicator"] == "igd_plus")
                    .collect();
                let median_count =
                    |d: &str| hv.iter().filter(|c| c["median_direction"] == d).count();
                let a_count = |rows: &[&Row]| {
                    rows.iter()
                        .filter(|c| c["a12_better"].parse::<f64>().unwrap() > 0.5)
                        .count()
                };
                let sig = |rows: &[&Row], d: &str| {
                    rows.iter()
                        .filter(|c| c["significant_direction"] == d)
                        .count()
                };
                let both = hv
                    .iter()
                    .filter(|h| {
                        h["a12_better"].parse::<f64>().unwrap() > 0.5
                            && igd.iter().any(|i| {
                                i["problem"] == h["problem"]
                                    && i["alg"] == h["alg"]
                                    && i["a12_better"].parse::<f64>().unwrap() > 0.5
                            })
                    })
                    .count();
                md += &format!("| {model} | {} | {point} | {} | {}/{}/{}/{} | {} | {} | {both} | {}/{} | {}/{} |\n",measure.name(),hv.len(),median_count("higher"),median_count("lower"),median_count("equal"),median_count("undefined"),a_count(&hv),a_count(&igd),sig(&hv,"better"),sig(&hv,"worse"),sig(&igd,"better"),sig(&igd,"worse"));
                counts.push(serde_json::json!({"model":model,"measure":measure.name(),"budget_point":point,"settings":hv.len(),"hv_higher":median_count("higher"),"hv_lower":median_count("lower"),"hv_equal":median_count("equal"),"hv_undefined":median_count("undefined"),"hv_a12_better":a_count(&hv),"igd_plus_a12_better":a_count(&igd),"both_a12_better":both,"hv_significant_better":sig(&hv,"better"),"hv_significant_worse":sig(&hv,"worse"),"igd_plus_significant_better":sig(&igd,"better"),"igd_plus_significant_worse":sig(&igd,"worse")}));
            }
        }
    }
    let cpu: f64 = runs.iter().map(|r| r.cpu_seconds).sum();
    let wall: f64 = runs.iter().map(|r| r.wall_seconds).sum();
    let estimate =
        cpu * (1176. / runs.len() as f64) * (250. / runs[0].config.generations as f64) / 16.;
    let not_reached = summaries
        .iter()
        .map(|r| r["budget_not_reached"].parse::<usize>().unwrap())
        .sum::<usize>();
    md += &format!("\n## Costs and coverage\n\nCost ratios use generation {final_gen}: median of seed-paired normalized/R0 ratios (also ratio of medians). The reach generation is the first recorded generation where the median cumulative cost is at least B_final; NaN/not_reached means the saved horizon is too short. Selection uses recorded checkpoints. Budget-not-reached counts in summary/curve CSVs identify runs whose last checkpoint is still below the requested budget; the prescribed last-checkpoint rule still applies. Across all summary rows: {not_reached} such run/budget entries.\n\nSummed thread CPU time: {cpu:.6} s; summed per-run wall time: {wall:.6} s. Estimated full 1,176-run × 250-generation grid at 16 workers: {estimate:.3} s, from CPU × (1176 / observed runs) × (250 / observed generations) / 16. This extrapolation assumes linear generation and worker scaling; initialization, contention, instrumentation and changing populations affect it. It excludes analysis, validation and JSON output. No full grid was launched by this analysis.\n\nCurves use a common union of checkpoint costs plus both baseline budgets and zero, evaluating each seed’s last eligible front before taking HV quartiles. Each poslog P2 algorithm/measure file includes all representations. References are saved under references/. Source fingerprint: `{}`.\n",runs[0].source_fingerprint);
    fs::write(out.join("BUDGET_SUMMARY.md"), md)?;
    let report = serde_json::json!({"hw_flop_weights":weights,"reference_measure":"flops","runs":runs.len(),"generations":runs[0].config.generations,"early_generation":early,"final_generation":final_gen,"seeds":seeds,"summary_rows":summaries.len(),"comparison_rows":comparisons.len(),"cost_rows":costs.len(),"sum_cpu_seconds":cpu,"sum_wall_seconds":wall,"estimated_full_16_worker_seconds":estimate,"counts":counts,"references":references,"source_fingerprint":runs[0].source_fingerprint});
    run::atomic_json(&out.join("budget_metadata.json"), &report)?;
    Ok(report)
}
