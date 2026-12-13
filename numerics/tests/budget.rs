use eml_symmetry_normalization::{
    budget::{self, Category, Counts},
    budget_analysis::{self, HwFlopWeights, Measure},
    metrics,
    model::{self, Graph, Representation},
    optim, run,
};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha8Rng;

fn measured(f: impl FnOnce()) -> budget::Budget {
    let _session = budget::Session::start();
    f();
    budget::snapshot()
}
fn config(rep: &str, alg: &str, generations: usize) -> run::Config {
    run::Config {
        model: "poslog".into(),
        problem: "P1".into(),
        rep: rep.into(),
        alg: alg.into(),
        seed: 0,
        generations,
    }
}
#[test]
fn hardware_weights_formula_and_validation() {
    for invalid in ["", "1", "1,2,3", "NaN,1", "1,inf", "-1,2", "1,-2", "0,0"] {
        assert!(invalid.parse::<HwFlopWeights>().is_err(), "{invalid}");
    }
    let c = run::Checkpoint {
        generation: 1,
        evaluations: 1,
        seconds: 1.,
        wall_seconds: 1.,
        cpu_seconds: 1.,
        budget: budget::Budget {
            flops: 100,
            elem_calls: 4,
            ..Default::default()
        },
        feasible_count: 0,
        front: vec![],
    };
    assert_eq!(
        Measure::HwFlops.value(&c, HwFlopWeights::default()),
        0.758 * 96. + 22.86 * 4.
    );
    assert_eq!(Measure::HwFlops.value(&c, "2,3".parse().unwrap()), 204.);
    assert_eq!(Measure::HwFlops.value(&c, "0,1".parse().unwrap()), 4.);
    assert_eq!(Measure::HwFlops.value(&c, "1,0".parse().unwrap()), 96.);
}
#[test]
fn one_gate_counts_by_hand_including_executed_log_branches() {
    for v in [
        0.,
        -0.,
        1.,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        f64::from_bits(0x7ff0000000000001),
    ] {
        assert_eq!(budget::is_nan(v), v.is_nan());
        assert_eq!(budget::is_finite(v), v.is_finite());
    }
    let graph = Graph {
        name: "one".into(),
        edges: vec![(-1, -1)],
        exposed: vec![0],
    };
    for (model, f, flops, elem, cmp) in [
        ("poslog", 2., 10, 2, 2),
        ("poslog", -2., 10, 2, 2),
        ("poslog", f64::NAN, 10, 2, 1),
        ("stab", 2., 13, 4, 1),
        ("stab", -2., 13, 4, 1),
        ("stab", f64::NAN, 10, 2, 0),
    ] {
        let b = measured(|| {
            model::evaluate(&[[1., 0.5, 0.2, 1., 0., f]], &graph, model, &[1.]);
        });
        assert_eq!(b.eml_calls, 1);
        assert_eq!(
            b.by_category.model,
            Counts {
                flops,
                elem_calls: elem,
                fp_compares: cmp
            }
        );
        assert_eq!(b.flops, flops);
    }
}
#[test]
fn decode_costs_are_zero_for_original_coordinates() {
    for graph in ["A", "B", "B2"] {
        for rep in ["R0", "RX", "RXZ", "RXYZ"] {
            let r = Representation::new(Graph::new(graph), rep);
            let x = vec![0.2; r.bounds.len()];
            let b = measured(|| {
                r.decode(&x);
            });
            let angles = r.slots.iter().filter(|(_, j)| *j >= 6).count() as u64;
            assert_eq!(b.flops, 2 * angles);
            assert_eq!(b.elem_calls, 2 * angles);
            assert_eq!(b.by_category.decode.flops, b.flops);
            if rep == "R0" {
                assert_eq!(b.flops, 0);
            }
        }
    }
}
#[test]
fn objective_variation_and_short_circuit_counts() {
    let theta = vec![[1., 0., 0., 0., 0., 1.]; 3];
    let b = measured(|| {
        model::objectives(&theta, "P1", "poslog");
    });
    assert_eq!(
        b.by_category.objectives,
        Counts {
            flops: 642,
            elem_calls: 64,
            fp_compares: 0
        }
    );
    assert_eq!(b.by_category.other.flops, 128);
    for (u, expected) in [(0.25, 15), (0.75, 16)] {
        let b = measured(|| {
            optim::pm_value(0., 3., u);
        });
        assert_eq!(b.flops, expected);
        assert_eq!(b.elem_calls, 2);
        assert_eq!(b.fp_compares, 4);
    }
    for (u, expected) in [(0.1, 34), (0.9, 38)] {
        let b = measured(|| {
            optim::sbx_values(-1., 1., 3., 15., u, false);
        });
        assert_eq!(b.flops, expected);
        assert_eq!(b.elem_calls, 4);
        assert_eq!(b.fp_compares, 11);
    }
    let b = measured(|| {
        optim::sbx_values(1., 1., 3., 15., 0.5, false);
    });
    assert_eq!((b.flops, b.fp_compares), (1, 1));
    let b = measured(|| {
        assert!(!metrics::dominates(&[2., 0.], &[1., 3.]));
    });
    assert_eq!(b.fp_compares, 1);
    let b = measured(|| {
        assert!(metrics::dominates(&[1., 0.], &[2., 3.]));
    });
    assert_eq!(b.fp_compares, 3);
    let b = measured(|| {
        optim::duplicate(&[0., 1.], &[0., 1.]);
    });
    assert_eq!((b.flops, b.elem_calls, b.fp_compares), (7, 1, 1));
    let b = measured(|| {
        optim::tchebycheff(&[1., 2.], &[0.5, 0.5], &[0., 0.]);
    });
    assert_eq!((b.flops, b.fp_compares), (4, 2));
}
#[test]
fn rng_stream_is_unchanged_and_sessions_are_isolated() {
    let mut a = ChaCha8Rng::seed_from_u64(6);
    let mut b = a.clone();
    let result = measured(|| {
        for _ in 0..100 {
            assert_eq!(budget::random(&mut a), b.random::<f64>());
            assert_eq!(budget::random_range(&mut a, 3.), b.random_range(-3.0..3.0));
            assert_eq!(budget::coin(&mut a), b.random_bool(0.5));
        }
        budget::uncounted(|| budget::add(999, 999, 999));
    });
    assert_eq!((result.flops, result.fp_compares), (500, 200));
    assert_eq!(measured(|| {}).flops, 0);
    let handles: Vec<_> = (1..=3)
        .map(|i| {
            std::thread::spawn(move || {
                measured(|| {
                    let _scope = budget::scope(Category::Decode);
                    budget::add(i, 0, 0);
                })
            })
        })
        .collect();
    for (i, h) in handles.into_iter().enumerate() {
        assert_eq!(h.join().unwrap().flops, i as u64 + 1);
    }
}
#[test]
fn run_counts_checkpoints_budget_boundaries_and_archive_validation() {
    let weights = HwFlopWeights::default();
    for (rep, alg) in [
        ("R0", "nsga2"),
        ("RXYZ", "nsga2"),
        ("R0", "moead"),
        ("RXYZ", "moead"),
    ] {
        let r = run::optimize(&config(rep, alg, 30)).unwrap();
        run::validate(&r).unwrap();
        assert_eq!(
            r.checkpoints
                .iter()
                .map(|c| c.generation)
                .collect::<Vec<_>>(),
            (1..=20).chain([30]).collect::<Vec<_>>()
        );
        assert_eq!(r.budget.eml_calls, r.n_eval as u64 * 64 * 3);
        for c in &r.checkpoints {
            assert_eq!(c.budget.eml_calls, c.evaluations as u64 * 64 * 3);
        }
        for measure in Measure::ALL {
            assert_eq!(
                budget_analysis::checkpoint_at(&r, measure, 0., weights),
                None
            );
            let b = measure.value(&r.checkpoints[9], weights);
            assert_eq!(
                budget_analysis::checkpoint_at(&r, measure, b, weights),
                Some(9)
            );
            let between = (b + measure.value(&r.checkpoints[10], weights)) / 2.;
            assert_eq!(
                budget_analysis::checkpoint_at(&r, measure, between, weights),
                Some(9)
            );
            assert_eq!(
                budget_analysis::checkpoint_at(&r, measure, f64::INFINITY, weights),
                Some(20)
            );
        }
        if rep == "R0" {
            assert_eq!(r.budget.by_category.decode.flops, 0);
        }
        let mut corrupt = r.clone();
        corrupt.checkpoints[0].budget.eml_calls += 1;
        assert!(run::validate(&corrupt).is_err());
        let mut corrupt = r.clone();
        corrupt.checkpoints[0].budget.by_category.decode.flops += 1;
        assert!(run::validate(&corrupt).is_err());
        let mut legacy = r.clone();
        legacy.schema = 1;
        legacy.checkpoints.retain(|c| c.generation % 10 == 0);
        run::validate(&legacy).unwrap();
        let mut json = serde_json::to_value(&legacy).unwrap();
        let fields = [
            "eml_calls",
            "flops",
            "elem_calls",
            "fp_compares",
            "by_category",
            "cpu_seconds",
        ];
        for key in fields {
            json.as_object_mut().unwrap().remove(key);
        }
        for c in json["checkpoints"].as_array_mut().unwrap() {
            for key in fields {
                c.as_object_mut().unwrap().remove(key);
            }
            c.as_object_mut().unwrap().remove("wall_seconds");
        }
        let legacy: run::Run = serde_json::from_value(json).unwrap();
        run::validate(&legacy).unwrap();
    }
}
#[test]
fn balanced_pipeline_families_references_and_input_rejection() {
    let weights = HwFlopWeights::default();
    // P2 also exercises the equal-budget curve writer.
    let config = |rep, alg, generations| {
        let mut c = config(rep, alg, generations);
        c.problem = "P2".into();
        c
    };
    let out = std::env::temp_dir().join(format!(
        "eml-budget-test-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let raw = out.join("raw");
    for rep in model::reps("poslog") {
        for alg in ["nsga2", "moead"] {
            for seed in 0..2 {
                let mut c = config(rep, alg, 2);
                c.seed = seed;
                run::run_one(&c, &raw).unwrap();
            }
        }
    }
    let report = budget_analysis::analyze(&raw, &out.join("analysis"), 1, 2, weights).unwrap();
    assert_eq!(report["runs"], 16);
    assert_eq!(report["summary_rows"], 64);
    assert_eq!(report["comparison_rows"], 96);
    assert_eq!(report["cost_rows"], 32);
    assert_eq!(
        report["hw_flop_weights"],
        serde_json::json!({"a":0.758,"b":22.86})
    );
    assert_eq!(report["reference_measure"], "flops");
    let mut union = vec![];
    for alg in ["nsga2", "moead"] {
        let mut costs = vec![];
        for seed in 0..2 {
            let mut c = config("R0", alg, 2);
            c.seed = seed;
            let r = run::read(&raw.join(c.filename())).unwrap();
            costs.push(r.checkpoints[1].budget.flops as f64);
        }
        let threshold = (costs[0] + costs[1]) / 2.;
        for rep in model::reps("poslog") {
            for seed in 0..2 {
                let mut c = config(rep, alg, 2);
                c.seed = seed;
                let r = run::read(&raw.join(c.filename())).unwrap();
                if let Some(c) = r
                    .checkpoints
                    .iter()
                    .rev()
                    .find(|c| c.budget.flops as f64 <= threshold)
                {
                    union.extend(c.front.clone());
                }
            }
        }
    }
    let reference: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(out.join("analysis/references/poslog_P2.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(
        reference["front"],
        serde_json::to_value(metrics::nondominated(union)).unwrap()
    );
    let text = std::fs::read_to_string(out.join("analysis/budget_comparisons.csv")).unwrap();
    let mut lines = text.lines();
    let fields: Vec<_> = lines.next().unwrap().split(",").collect();
    let family = fields
        .iter()
        .position(|&s| s == "holm_family_size")
        .unwrap();
    for line in lines {
        assert_eq!(line.split(",").nth(family), Some("24"));
    }
    // Exercise the CLI override end to end. With A=B=1 hardware costs must
    // reproduce software costs in budgets, statistics, coverage, ratios, curves.
    let status = std::process::Command::new(env!("CARGO_BIN_EXE_eml-budget"))
        .arg("--raw-dir")
        .arg(&raw)
        .arg("--out")
        .arg(out.join("unity"))
        .args([
            "--early-generation",
            "1",
            "--final-generation",
            "2",
            "--hw-flop-weights",
            "1,1",
        ])
        .stdout(std::process::Stdio::null())
        .status()
        .unwrap();
    assert!(status.success());
    for file in [
        "budget_summary.csv",
        "budget_comparisons.csv",
        "cost_ratios.csv",
    ] {
        let text = std::fs::read_to_string(out.join("unity").join(file)).unwrap();
        let mut lines = text.lines();
        let fields: Vec<_> = lines.next().unwrap().split(',').collect();
        let measure = fields.iter().position(|&s| s == "measure").unwrap();
        let rows: Vec<Vec<_>> = lines.map(|line| line.split(',').collect()).collect();
        let for_measure = |name| {
            rows.iter()
                .filter(|r| r[measure] == name)
                .map(|r| {
                    r.iter()
                        .enumerate()
                        .filter(|(i, _)| *i != measure)
                        .map(|(_, v)| *v)
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(for_measure("hw_flops"), for_measure("flops"), "{file}");
        if file == "cost_ratios.csv" {
            for suffix in ["ratio_median", "ratio_of_medians"] {
                let sw = fields
                    .iter()
                    .position(|s| *s == format!("flops_{suffix}"))
                    .unwrap();
                let hw = fields
                    .iter()
                    .position(|s| *s == format!("hw_flops_{suffix}"))
                    .unwrap();
                for row in &rows {
                    assert_eq!(row[hw], row[sw]);
                }
            }
        }
    }
    for alg in ["nsga2", "moead"] {
        let read_curve = |measure| {
            std::fs::read_to_string(
                out.join("unity/curves")
                    .join(format!("poslog_P2_{alg}_{measure}.csv")),
            )
            .unwrap()
        };
        assert_eq!(
            read_curve("hw_flops").replace("hw_flops", "flops"),
            read_curve("flops")
        );
    }
    assert_eq!(
        std::fs::read(out.join("analysis/references/poslog_P2.json")).unwrap(),
        std::fs::read(out.join("unity/references/poslog_P2.json")).unwrap()
    );
    assert!(budget_analysis::analyze(&raw, &out.join("bad"), 1, 20, weights).is_err());
    let p = raw.join(config("R0", "nsga2", 2).filename());
    std::fs::remove_file(&p).unwrap();
    assert!(budget_analysis::analyze(&raw, &out.join("bad"), 1, 2, weights).is_err());
    std::fs::remove_dir_all(out).unwrap();
}
