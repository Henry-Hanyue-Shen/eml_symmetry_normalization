use crate::{
    metrics::*,
    model::reps,
    run::{self, Result, Run},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
pub(crate) type Row = BTreeMap<String, String>;
pub(crate) fn row(pairs: &[(&str, String)]) -> Row {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), v.clone()))
        .collect()
}
pub(crate) fn put(r: &mut Row, key: &str, x: impl ToString) {
    r.insert(key.into(), x.to_string());
}
fn number(r: &Row, k: &str) -> f64 {
    r[k].parse().unwrap()
}
pub(crate) fn csv(path: &Path, rows: &[Row], fields: &[&str]) -> Result<()> {
    fs::create_dir_all(path.parent().unwrap())?;
    let escape = |s: &str| {
        if s.contains([',', '"', '\n']) {
            format!("\"{}\"", s.replace('"', "\"\""))
        } else {
            s.to_string()
        }
    };
    let mut s = fields.join(",") + "\n";
    for r in rows {
        s.push_str(
            &fields
                .iter()
                .map(|k| escape(r.get(*k).map(String::as_str).unwrap_or("NaN")))
                .collect::<Vec<_>>()
                .join(","),
        );
        s.push('\n');
    }
    fs::write(path, s)?;
    Ok(())
}
const PER: &[&str] = &[
    "model",
    "problem",
    "rep",
    "alg",
    "seed",
    "generations",
    "dimension",
    "n_eval",
    "hv",
    "igd_plus",
    "wall_seconds",
    "feasible_final",
    "feasible_final_count",
    "front_size",
    "exp_clipped_fraction",
    "nonfinite_evaluations",
];
const SUMMARY: &[&str] = &[
    "model",
    "problem",
    "alg",
    "rep",
    "n",
    "generations",
    "dimension",
    "hv_q1",
    "hv_median",
    "hv_q3",
    "hv_iqr",
    "igd_plus_q1",
    "igd_plus_median",
    "igd_plus_q3",
    "igd_plus_iqr",
    "feasible_run_fraction",
    "wall_seconds_median",
    "exp_clipped_fraction_median",
    "hv_p_raw",
    "hv_p_holm",
    "hv_a12_better",
    "igd_plus_p_raw",
    "igd_plus_p_holm",
    "igd_plus_a12_better",
];
const COMP: &[&str] = &[
    "model",
    "problem",
    "alg",
    "rep",
    "baseline",
    "metric",
    "n_normalized",
    "n_baseline",
    "u",
    "p_raw",
    "p_holm",
    "a12_better",
];
const CURVE: &[&str] = &[
    "rep",
    "generation",
    "n",
    "evaluations",
    "evaluations_min",
    "evaluations_max",
    "hv_q1",
    "hv_median",
    "hv_q3",
    "igd_plus_q1",
    "igd_plus_median",
    "igd_plus_q3",
];
pub(crate) fn stats(r: &mut Row, metric: &str, values: &[f64], iqr: bool) {
    let [q1, med, q3] = quartiles(values);
    for (k, v) in [("q1", q1), ("median", med), ("q3", q3)] {
        put(r, &format!("{metric}_{k}"), v)
    }
    if iqr {
        put(r, &format!("{metric}_iqr"), q3 - q1)
    }
}
pub fn analyze(raw: &Path, out: &Path) -> Result<serde_json::Value> {
    let mut files = fs::read_dir(raw)?
        .map(|e| e.map(|e| e.path()))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    files.retain(|p| p.extension().is_some_and(|e| e == "json"));
    files.sort();
    let runs: Vec<Run> = files.iter().map(|p| run::read(p)).collect::<Result<_>>()?;
    if runs.is_empty() {
        return Err("no run JSON files".into());
    }
    let mut ids = BTreeSet::new();
    let mut regimes = BTreeSet::new();
    let mut seeds = BTreeSet::new();
    for r in &runs {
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
    }
    if regimes.len() != 1 {
        return Err("mixed generation budgets, source fingerprints, or RNG versions".into());
    }
    let generations = runs[0].config.generations;
    let mut missing = vec![];
    for m in ["poslog", "stab"] {
        for p in ["P1", "P2", "P3", "P4"] {
            for a in ["nsga2", "moead"] {
                for r in reps(m) {
                    for &s in &seeds {
                        if !ids.contains(&(m.into(), p.into(), a.into(), (*r).into(), s)) {
                            missing.push((m, p, a, *r, s));
                        }
                    }
                }
            }
        }
    }
    let mut groups: BTreeMap<(String, String), Vec<&Run>> = BTreeMap::new();
    for r in &runs {
        groups
            .entry((r.config.model.clone(), r.config.problem.clone()))
            .or_default()
            .push(r);
    }
    let mut references = BTreeMap::new();
    let mut reference_info = vec![];
    for (key, group) in groups {
        let f = nondominated(group.iter().flat_map(|r| r.final_front.clone()).collect());
        let m = group[0].n_obj;
        let ideal: Vec<_> = (0..m)
            .map(|j| f.iter().map(|p| p[j]).fold(f64::INFINITY, f64::min))
            .collect();
        let nadir: Vec<_> = (0..m)
            .map(|j| f.iter().map(|p| p[j]).fold(f64::NEG_INFINITY, f64::max))
            .collect();
        let degenerate: Vec<_> = (0..m).filter(|&j| nadir[j] == ideal[j]).collect();
        let scale: Vec<_> = (0..m)
            .map(|j| {
                if nadir[j] == ideal[j] {
                    1.
                } else {
                    nadir[j] - ideal[j]
                }
            })
            .collect();
        let normalized: Vec<Vec<f64>> = f
            .iter()
            .map(|p| (0..m).map(|j| (p[j] - ideal[j]) / scale[j]).collect())
            .collect();
        let fields: Vec<_> = (0..m).map(|i| format!("f{}", i + 1)).collect();
        let rows: Vec<Row> = f
            .iter()
            .map(|p| {
                fields
                    .iter()
                    .zip(p)
                    .map(|(k, v)| (k.clone(), v.to_string()))
                    .collect()
            })
            .collect();
        csv(
            &out.join(format!("references/{}_{}.csv", key.0, key.1)),
            &rows,
            &fields.iter().map(String::as_str).collect::<Vec<_>>(),
        )?;
        let info = serde_json::json!({"model":key.0,"problem":key.1,"points":f.len(),"ideal":ideal,"nadir":nadir,"degenerate_axes":degenerate});
        run::atomic_json(
            &out.join(format!("references/{}_{}.json", key.0, key.1)),
            &serde_json::json!({"F":f,"ideal":ideal,"nadir":nadir,"scale":scale,"normalized":normalized,"degenerate_axes":degenerate}),
        )?;
        reference_info.push(info);
        references.insert(key, (ideal, scale, normalized));
    }
    let mut per = vec![];
    let mut checkpoints = vec![];
    for r in &runs {
        let c = &r.config;
        let (ideal, scale, reference) = &references[&(c.model.clone(), c.problem.clone())];
        let base = row(&[
            ("model", c.model.clone()),
            ("problem", c.problem.clone()),
            ("rep", c.rep.clone()),
            ("alg", c.alg.clone()),
            ("seed", c.seed.to_string()),
            ("generations", c.generations.to_string()),
            ("dimension", r.dimension.to_string()),
        ]);
        let mut v = base.clone();
        let (hv, igd) = indicators(&r.final_front, ideal, scale, reference);
        let feasible = r.population.iter().filter(|p| p.g <= 0.).count();
        for (k, x) in [
            ("n_eval", r.n_eval as f64),
            ("hv", hv),
            ("igd_plus", igd),
            ("wall_seconds", r.wall_seconds),
            ("feasible_final", f64::from(feasible > 0)),
            ("feasible_final_count", feasible as f64),
            ("front_size", r.final_front.len() as f64),
            (
                "exp_clipped_fraction",
                r.exp_overflow_evaluations as f64 / r.n_eval as f64,
            ),
            ("nonfinite_evaluations", r.nonfinite_evaluations as f64),
        ] {
            put(&mut v, k, x);
        }
        per.push(v);
        for cp in &r.checkpoints {
            let mut v = base.clone();
            let (hv, igd) = indicators(&cp.front, ideal, scale, reference);
            put(&mut v, "generation", cp.generation);
            put(&mut v, "evaluations", cp.evaluations);
            put(&mut v, "hv", hv);
            put(&mut v, "igd_plus", igd);
            checkpoints.push(v);
        }
    }
    csv(&out.join("per_run.csv"), &per, PER)?;
    let mut groups: BTreeMap<Vec<String>, Vec<&Row>> = BTreeMap::new();
    for r in &per {
        groups
            .entry(
                ["model", "problem", "alg", "rep"]
                    .map(|k| r[k].clone())
                    .to_vec(),
            )
            .or_default()
            .push(r);
    }
    let mut summaries = vec![];
    let mut comparisons = vec![];
    for (key, rows) in &groups {
        let mut s: Row = ["model", "problem", "alg", "rep"]
            .into_iter()
            .zip(key.iter().cloned())
            .map(|(k, v)| (k.into(), v))
            .collect();
        put(&mut s, "n", rows.len());
        put(&mut s, "generations", generations);
        put(&mut s, "dimension", &rows[0]["dimension"]);
        for metric in ["hv", "igd_plus"] {
            let values: Vec<_> = rows.iter().map(|r| number(r, metric)).collect();
            stats(&mut s, metric, &values, true);
            if key[3] != "R0" {
                let mut bkey = key.clone();
                bkey[3] = "R0".into();
                let baseline: Vec<_> = groups
                    .get(&bkey)
                    .into_iter()
                    .flatten()
                    .map(|r| number(r, metric))
                    .collect();
                let (u, p, a) = mann_whitney(&values, &baseline);
                let mut c = s
                    .iter()
                    .filter(|(k, _)| ["model", "problem", "alg", "rep"].contains(&k.as_str()))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                put(&mut c, "baseline", "R0");
                put(&mut c, "metric", metric);
                put(&mut c, "n_normalized", values.len());
                put(&mut c, "n_baseline", baseline.len());
                put(&mut c, "u", u);
                put(&mut c, "p_raw", p);
                put(
                    &mut c,
                    "a12_better",
                    if metric == "hv" { a } else { 1. - a },
                );
                comparisons.push(c);
            }
        }
        put(
            &mut s,
            "feasible_run_fraction",
            rows.iter()
                .map(|r| number(r, "feasible_final"))
                .sum::<f64>()
                / rows.len() as f64,
        );
        for metric in ["wall_seconds", "exp_clipped_fraction"] {
            put(
                &mut s,
                &format!("{metric}_median"),
                quartiles(&rows.iter().map(|r| number(r, metric)).collect::<Vec<_>>())[1],
            );
        }
        summaries.push(s);
    }
    for model in ["poslog", "stab"] {
        let ids: Vec<_> = (0..comparisons.len())
            .filter(|&i| comparisons[i]["model"] == model)
            .collect();
        let corrected = holm(
            &ids.iter()
                .map(|&i| number(&comparisons[i], "p_raw"))
                .collect::<Vec<_>>(),
        );
        for (&i, p) in ids.iter().zip(corrected) {
            put(&mut comparisons[i], "p_holm", p);
        }
    }
    for s in &mut summaries {
        for metric in ["hv", "igd_plus"] {
            let c = comparisons.iter().find(|c| {
                c["metric"] == metric
                    && ["model", "problem", "alg", "rep"]
                        .iter()
                        .all(|k| c[*k] == s[*k])
            });
            for suffix in ["p_raw", "p_holm", "a12_better"] {
                put(
                    s,
                    &format!("{metric}_{suffix}"),
                    c.map(|c| c[suffix].as_str()).unwrap_or("NaN"),
                );
            }
        }
    }
    csv(&out.join("summary.csv"), &summaries, SUMMARY)?;
    csv(&out.join("comparisons.csv"), &comparisons, COMP)?;
    let mut groups: BTreeMap<(String, String, String, String, usize), Vec<&Row>> = BTreeMap::new();
    for r in &checkpoints {
        groups
            .entry((
                r["model"].clone(),
                r["problem"].clone(),
                r["alg"].clone(),
                r["rep"].clone(),
                r["generation"].parse()?,
            ))
            .or_default()
            .push(r);
    }
    let mut curves: BTreeMap<String, Vec<Row>> = BTreeMap::new();
    for ((m, p, a, rep, g), rows) in groups {
        let mut r = row(&[
            ("rep", rep),
            ("generation", g.to_string()),
            ("n", rows.len().to_string()),
        ]);
        let evals: Vec<_> = rows.iter().map(|r| number(r, "evaluations")).collect();
        put(&mut r, "evaluations", quartiles(&evals)[1]);
        put(
            &mut r,
            "evaluations_min",
            evals.iter().copied().fold(f64::INFINITY, f64::min),
        );
        put(
            &mut r,
            "evaluations_max",
            evals.iter().copied().fold(0., f64::max),
        );
        for metric in ["hv", "igd_plus"] {
            stats(
                &mut r,
                metric,
                &rows.iter().map(|r| number(r, metric)).collect::<Vec<_>>(),
                false,
            );
        }
        curves.entry(format!("{m}_{p}_{a}")).or_default().push(r);
    }
    for (k, rows) in curves {
        csv(&out.join(format!("curves/{k}.csv")), &rows, CURVE)?;
    }
    let sum = runs.iter().map(|r| r.wall_seconds).sum::<f64>();
    let estimate = if missing.is_empty() {
        Some(sum * 200. / generations as f64 * 21. / seeds.len() as f64 / 16.)
    } else {
        None
    };
    let report = serde_json::json!({"raw_dir":raw,"runs":runs.len(),"generations":generations,"seeds":seeds,"missing_runs":missing,"sum_run_seconds":sum,"median_run_seconds":quartiles(&runs.iter().map(|r|r.wall_seconds).collect::<Vec<_>>())[1],"estimated_full_16_worker_seconds":estimate,"references":reference_info,"source_fingerprint":runs[0].source_fingerprint});
    run::atomic_json(&out.join("analysis_metadata.json"), &report)?;
    let mut md=format!("# EML search results\n\n{} runs; {} generations; seeds {:?}; {} missing cells for observed seeds.\n\n{}\n\nReferences pool nondominated final feasible fronts across all representations, algorithms and seeds per model/problem. HV uses clipped normalized points and reference 1.1; IGD+ uses unclipped points. Empty fronts: HV 0, IGD+ infinity. Empty references: NaN. Zero-range axes use scale 1.\n\nTwo-sided asymptotic Mann–Whitney U uses tie and continuity correction. Holm families pool both metrics and all comparisons within each model. A12 is oriented toward improvement.\n\n| Model | Problem | Algorithm | Rep | n | HV median [Q1, Q3] | IGD+ median [Q1, Q3] | Feasible runs | Median seconds |\n|---|---|---|---|---:|---|---|---:|---:|\n",runs.len(),generations,seeds,missing.len(),if generations==200&&seeds==(0..21).collect()&&missing.is_empty(){"Full-budget results."}else{"**Smoke or partial grid: no full-experiment conclusions.**"});
    for s in &summaries {
        md+=&format!("| {} | {} | {} | {} | {} | {:.5} [{:.5}, {:.5}] | {:.5} [{:.5}, {:.5}] | {} | {:.5} |\n",s["model"],s["problem"],s["alg"],s["rep"],s["n"],number(s,"hv_median"),number(s,"hv_q1"),number(s,"hv_q3"),number(s,"igd_plus_median"),number(s,"igd_plus_q1"),number(s,"igd_plus_q3"),s["feasible_run_fraction"],number(s,"wall_seconds_median"));
    }
    md+=&format!("\nSummed run time: {sum:.6} s. Estimated full-grid time at 16 workers: {estimate:?} s, using summed time × (200/{generations}) × (21/{}) / 16. This assumes linear budget and worker scaling; excludes analysis and may change with contention and convergence.\n\nCSV columns retain Python names; exp_clipped_fraction counts exponential overflow in this exact model. Rust RNG differs from Python. Printed paper experiment numbers remain in ../data/experiment_v2.\n",seeds.len());
    for info in reference_info {
        md += &format!("\nReference: `{info}`\n");
    }
    fs::write(out.join("SUMMARY.md"), md)?;
    Ok(report)
}
