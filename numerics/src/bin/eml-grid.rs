use eml_symmetry_normalization::{
    cli,
    model::reps,
    run::{self, Config},
};
use rayon::prelude::*;
use std::{
    path::PathBuf,
    time::{Instant, SystemTime, UNIX_EPOCH},
};
fn main() {
    cli::entry(|| {
        let a = cli::args(&[
            "--model",
            "--problem",
            "--rep",
            "--alg",
            "--seed",
            "--generations",
            "--all",
            "--smoke",
            "--workers",
            "--out",
            "--seeds",
            "--help",
        ])?;
        if a.contains_key("--help") {
            println!("eml-grid --model poslog --problem P1 --rep R0 --alg nsga2 --seed 0 [--generations 200] [--out DIR]\neml-grid --all [--generations 250] [--smoke] [--seeds 0,1] [--workers 4] [--out DIR]");
            return Ok(());
        }
        let smoke = a.contains_key("--smoke");
        let generations = a
            .get("--generations")
            .map(|s| s.parse())
            .transpose()?
            .unwrap_or(if smoke { 20 } else { 200 });
        let out = PathBuf::from(a.get("--out").map(String::as_str).unwrap_or(if smoke {
            "results/smoke/raw"
        } else {
            "results/raw"
        }));
        let mut jobs = vec![];
        if a.contains_key("--all") || smoke {
            let seeds: Vec<u64> = if let Some(s) = a.get("--seeds") {
                s.split(',')
                    .map(str::parse)
                    .collect::<std::result::Result<_, _>>()?
            } else {
                (0..if smoke { 2 } else { 21 }).collect()
            };
            if seeds.is_empty()
                || seeds
                    .iter()
                    .collect::<std::collections::BTreeSet<_>>()
                    .len()
                    != seeds.len()
            {
                return Err("seeds must be distinct".into());
            }
            for model in ["poslog", "stab"] {
                for problem in ["P1", "P2", "P3", "P4"] {
                    for rep in reps(model) {
                        for alg in ["nsga2", "moead"] {
                            for &seed in &seeds {
                                jobs.push(Config {
                                    model: model.into(),
                                    problem: problem.into(),
                                    rep: (*rep).into(),
                                    alg: alg.into(),
                                    seed,
                                    generations,
                                });
                            }
                        }
                    }
                }
            }
        } else {
            let get = |key: &str| a.get(key).cloned().ok_or_else(|| format!("missing {key}"));
            jobs.push(Config {
                model: get("--model")?,
                problem: get("--problem")?,
                rep: get("--rep")?,
                alg: get("--alg")?,
                seed: get("--seed")?.parse()?,
                generations,
            });
        }
        let workers: usize = a
            .get("--workers")
            .map(|s| s.parse())
            .transpose()?
            .unwrap_or(4);
        if workers == 0 {
            return Err("workers must be positive".into());
        }
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()?;
        let started = Instant::now();
        let results = pool.install(|| {
            jobs.par_iter()
                .map(|c| {
                    let r = run::run_one(c, &out);
                    if let Ok((p, skip, t)) = &r {
                        println!(
                            "{} {} {:.6}s",
                            if *skip { "SKIP" } else { "DONE" },
                            p.file_name().unwrap().to_string_lossy(),
                            t
                        );
                    }
                    r
                })
                .collect::<Vec<_>>()
        });
        let mut skipped = 0;
        let mut sum = 0.;
        let mut failures = vec![];
        for r in results {
            match r {
                Ok((_, s, t)) => {
                    skipped += usize::from(s);
                    if !s {
                        sum += t
                    }
                }
                Err(e) => failures.push(e.to_string()),
            }
        }
        let report = serde_json::json!({"runs":jobs.len(),"completed":jobs.len()-skipped-failures.len(),"skipped":skipped,"workers":workers,"generations":generations,"elapsed_seconds":started.elapsed().as_secs_f64(),"sum_run_seconds":sum,"failures":failures,"source_fingerprint":env!("EML_FINGERPRINT")});
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        run::atomic_json(
            &out.parent()
                .unwrap_or(&out)
                .join(format!("grid_{stamp}.json")),
            &report,
        )?;
        println!("{}", serde_json::to_string_pretty(&report)?);
        if !failures.is_empty() {
            return Err("grid failures".into());
        }
        Ok(())
    });
}
