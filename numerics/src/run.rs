use crate::{
    budget::{self as budget, Budget, Category::*},
    metrics,
    model::*,
    optim,
};
use rand::{seq::SliceRandom, SeedableRng};
use rand_chacha::ChaCha8Rng;
use serde::{Deserialize, Serialize};
use std::{
    fs,
    path::{Path, PathBuf},
    time::Instant,
};
pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Config {
    pub model: String,
    pub problem: String,
    pub rep: String,
    pub alg: String,
    pub seed: u64,
    pub generations: usize,
}
impl Config {
    pub fn validate(&self) -> Result<()> {
        if !["poslog", "stab"].contains(&self.model.as_str())
            || !["P1", "P2", "P3", "P4"].contains(&self.problem.as_str())
            || !reps(&self.model).contains(&self.rep.as_str())
            || !["nsga2", "moead"].contains(&self.alg.as_str())
            || self.generations == 0
        {
            return Err("invalid configuration".into());
        }
        Ok(())
    }
    pub fn filename(&self) -> String {
        format!(
            "{}_{}_{}_{}_s{:02}_g{:03}.json",
            self.model, self.problem, self.rep, self.alg, self.seed, self.generations
        )
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Checkpoint {
    pub generation: usize,
    pub evaluations: usize,
    pub seconds: f64,
    #[serde(default)]
    pub wall_seconds: f64,
    #[serde(default)]
    pub cpu_seconds: f64,
    #[serde(default, flatten)]
    pub budget: Budget,
    pub feasible_count: usize,
    pub front: Vec<Vec<f64>>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Run {
    pub schema: usize,
    pub source_fingerprint: String,
    pub rng: String,
    #[serde(flatten)]
    pub config: Config,
    pub dimension: usize,
    pub n_obj: usize,
    pub n_eval: usize,
    pub wall_seconds: f64,
    #[serde(default)]
    pub cpu_seconds: f64,
    #[serde(default, flatten)]
    pub budget: Budget,
    pub nonfinite_evaluations: usize,
    pub exp_overflow_evaluations: usize,
    pub population: Vec<Individual>,
    pub final_front: Vec<Vec<f64>>,
    pub checkpoints: Vec<Checkpoint>,
}
pub fn front(pop: &[Individual]) -> Vec<Vec<f64>> {
    metrics::nondominated(
        pop.iter()
            .filter(|p| p.g <= 0.)
            .map(|p| p.f.clone())
            .collect(),
    )
}
pub fn optimize(c: &Config) -> Result<Run> {
    c.validate()?;
    let start = Instant::now();
    let cpu_start = budget::thread_cpu_seconds()?;
    let _accounting = budget::Session::start();
    let (graph, terms) = spec(&c.problem);
    let rep = Representation::new(graph, &c.rep);
    let n = if terms.len() == 2 { 100 } else { 91 };
    let mut rng = ChaCha8Rng::seed_from_u64(c.seed);
    let evals = std::cell::Cell::new(0);
    let nonfinite = std::cell::Cell::new(0);
    let overflow = std::cell::Cell::new(0);
    let mut eval = |x: Vec<f64>| {
        let p = individual(x, &rep, &c.problem, &c.model, &c.alg);
        evals.set(evals.get() + 1);
        nonfinite.set(nonfinite.get() + usize::from(!p.numeric_ok));
        overflow.set(overflow.get() + usize::from(p.overflow));
        p
    };
    // Initialization also uses pymoo's coordinate duplicate elimination.
    let mut initial: Vec<Vec<f64>> = Vec::with_capacity(n);
    for _ in 0..n {
        let x: Vec<_> = rep
            .bounds
            .iter()
            .map(|&b| budget::random_range(&mut rng, b))
            .collect();
        if c.alg == "moead" || !initial.iter().any(|y| optim::duplicate(&x, y)) {
            initial.push(x);
        }
    }
    let mut pop: Vec<_> = initial.into_iter().map(&mut eval).collect();
    let dirs = optim::directions(terms.len());
    let neigh = optim::neighbors(&dirs);
    let selection_scope = budget::scope(SelectionSurvival);
    let mut ideal: Vec<_> = (0..terms.len())
        .map(|j| {
            pop.iter()
                .map(|p| p.fit[j])
                .fold(f64::INFINITY, budget::min)
        })
        .collect();
    if c.alg == "nsga2" {
        pop = optim::survival(pop, n, &mut rng);
    }
    drop(selection_scope);
    let mut checkpoints = vec![];
    for generation in 1..=c.generations {
        if generation > 1 {
            if c.alg == "nsga2" {
                let xs = optim::offspring(&pop, &rep.bounds, n, &mut rng);
                if xs.is_empty() {
                    return Err(
                        "NSGA-II could not generate any unique offspring after 100 attempts".into(),
                    );
                }
                pop.extend(xs.into_iter().map(&mut eval));
                pop = optim::survival(pop, n, &mut rng);
            } else {
                let _scope = budget::scope(SelectionSurvival);
                let mut order: Vec<_> = (0..n).collect();
                order.shuffle(&mut rng);
                for k in order {
                    let mut pool = if budget::lt(budget::random(&mut rng), 0.9) {
                        neigh[k].clone()
                    } else {
                        (0..n).collect()
                    };
                    pool.shuffle(&mut rng);
                    // InfillCriterion truncates to the first SBX child before
                    // MOEAD's random choice (which then has length one).
                    let (x, _) = optim::variation(
                        &pop[pool[0]].x,
                        &pop[pool[1]].x,
                        &rep.bounds,
                        true,
                        &mut rng,
                    );
                    let child = eval(x);
                    for (j, z) in ideal.iter_mut().enumerate() {
                        *z = budget::min(*z, child.fit[j]);
                    }
                    for &j in &neigh[k] {
                        if budget::lt(
                            optim::tchebycheff(&child.fit, &dirs[j], &ideal),
                            optim::tchebycheff(&pop[j].fit, &dirs[j], &ideal),
                        ) {
                            pop[j] = child.clone();
                        }
                    }
                }
            }
        }
        if generation <= 20 || generation % 10 == 0 || generation == c.generations {
            let (feasible_count, front) =
                budget::uncounted(|| (pop.iter().filter(|p| p.g <= 0.).count(), front(&pop)));
            let wall_seconds = start.elapsed().as_secs_f64();
            checkpoints.push(Checkpoint {
                generation,
                evaluations: evals.get(),
                seconds: wall_seconds,
                wall_seconds,
                cpu_seconds: budget::thread_cpu_seconds()? - cpu_start,
                budget: budget::snapshot(),
                feasible_count,
                front,
            });
        }
    }
    let final_front = checkpoints.last().unwrap().front.clone();
    Ok(Run {
        schema: 2,
        source_fingerprint: env!("EML_FINGERPRINT").into(),
        rng: "ChaCha8Rng rand_chacha 0.9".into(),
        config: c.clone(),
        dimension: rep.bounds.len(),
        n_obj: terms.len(),
        n_eval: evals.get(),
        wall_seconds: start.elapsed().as_secs_f64(),
        cpu_seconds: budget::thread_cpu_seconds()? - cpu_start,
        budget: budget::snapshot(),
        nonfinite_evaluations: nonfinite.get(),
        exp_overflow_evaluations: overflow.get(),
        population: pop,
        final_front,
        checkpoints,
    })
}
pub fn atomic_json(path: &Path, value: &impl Serialize) -> Result<()> {
    if let Some(p) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(p)?;
    }
    let temp = path.with_extension(format!("{}.tmp", std::process::id()));
    let mut f = fs::File::create(&temp)?;
    serde_json::to_writer(&mut f, value)?;
    f.sync_all()?;
    fs::rename(temp, path)?;
    Ok(())
}
pub fn read(path: &Path) -> Result<Run> {
    let r: Run = serde_json::from_reader(fs::File::open(path)?)?;
    validate(&r)?;
    Ok(r)
}
pub fn validate(r: &Run) -> Result<()> {
    r.config.validate()?;
    let n = if r.config.problem == "P4" { 91 } else { 100 };
    let (graph, terms) = spec(&r.config.problem);
    let rep = Representation::new(graph.clone(), &r.config.rep);
    let expected_checkpoints: Vec<_> = (1..=r.config.generations)
        .filter(|g| (r.schema >= 2 && *g <= 20) || *g % 10 == 0 || *g == r.config.generations)
        .collect();
    if ![1, 2].contains(&r.schema)
        || r.population.is_empty()
        || r.population.len() > n
        || r.n_obj != terms.len()
        || r.dimension != rep.bounds.len()
        || r.checkpoints
            .iter()
            .map(|c| c.generation)
            .collect::<Vec<_>>()
            != expected_checkpoints
        || r.population.iter().any(|p| {
            p.x.len() != r.dimension
                || p.f.len() != r.n_obj
                || !p.g.is_finite()
                || p.f.iter().any(|f| !f.is_finite())
                || p.x
                    .iter()
                    .zip(&rep.bounds)
                    .any(|(x, b)| !x.is_finite() || x.abs() > *b)
        })
        || r.checkpoints.iter().any(|c| {
            c.front
                .iter()
                .any(|f| f.len() != r.n_obj || f.iter().any(|v| !v.is_finite()))
                || c.feasible_count > n
                || c.evaluations > r.n_eval
                || !c.seconds.is_finite()
        })
        || r.checkpoints
            .windows(2)
            .any(|c| c[0].evaluations > c[1].evaluations || c[0].seconds > c[1].seconds)
        || r.nonfinite_evaluations > r.n_eval
        || r.exp_overflow_evaluations > r.n_eval
        || !r.wall_seconds.is_finite()
        || r.wall_seconds < 0.
        || r.checkpoints.last().map(|p| p.generation) != Some(r.config.generations)
        || r.checkpoints.last().map(|p| p.evaluations) != Some(r.n_eval)
        || r.checkpoints.last().map(|p| &p.front) != Some(&r.final_front)
        || front(&r.population) != r.final_front
    {
        return Err("malformed or incomplete run".into());
    }
    if r.schema == 2 {
        let valid = |b: &Budget, evals: usize| {
            b.eml_calls == evals as u64 * 64 * graph.m() as u64
                && b.flops == b.by_category.values().iter().map(|c| c.flops).sum::<u64>()
                && b.elem_calls
                    == b.by_category
                        .values()
                        .iter()
                        .map(|c| c.elem_calls)
                        .sum::<u64>()
                && b.fp_compares
                    == b.by_category
                        .values()
                        .iter()
                        .map(|c| c.fp_compares)
                        .sum::<u64>()
                && b.by_category
                    .values()
                    .iter()
                    .all(|c| c.elem_calls <= c.flops)
        };
        if !valid(&r.budget, r.n_eval)
            || !r.cpu_seconds.is_finite()
            || r.cpu_seconds < 0.
            || r.checkpoints.iter().any(|c| {
                !valid(&c.budget, c.evaluations)
                    || !c.cpu_seconds.is_finite()
                    || c.cpu_seconds < 0.
                    || c.wall_seconds != c.seconds
                    || c.seconds < 0.
                    || c.cpu_seconds > r.cpu_seconds
                    || c.wall_seconds > r.wall_seconds
            })
            || r.checkpoints.last().unwrap().budget != r.budget
            || r.checkpoints.windows(2).any(|c| {
                c[0].cpu_seconds > c[1].cpu_seconds
                    || c[0].budget.eml_calls > c[1].budget.eml_calls
                    || c[0]
                        .budget
                        .by_category
                        .values()
                        .iter()
                        .zip(c[1].budget.by_category.values())
                        .any(|(a, b)| {
                            a.flops > b.flops
                                || a.elem_calls > b.elem_calls
                                || a.fp_compares > b.fp_compares
                        })
            })
        {
            return Err("invalid or nonmonotone budget accounting".into());
        }
    }
    Ok(())
}
pub fn run_one(c: &Config, out: &Path) -> Result<(PathBuf, bool, f64)> {
    c.validate()?;
    let path = out.join(c.filename());
    if path.exists() {
        let r = read(&path)?;
        if r.config != *c || r.source_fingerprint != env!("EML_FINGERPRINT") {
            return Err(format!(
                "incompatible output {}; use a new directory",
                path.display()
            )
            .into());
        }
        return Ok((path, true, r.wall_seconds));
    }
    let r = optimize(c)?;
    validate(&r)?;
    atomic_json(&path, &r)?;
    Ok((path, false, r.wall_seconds))
}
