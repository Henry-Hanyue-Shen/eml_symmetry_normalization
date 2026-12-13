use crate::{
    bernstein as b,
    model::*,
    run::{atomic_json, Result},
};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha8Rng;
use serde_json::{json, Value};
use std::path::Path;
pub fn normalization_check(seed: u64, count: usize) -> Result<f64> {
    let mut rng = ChaCha8Rng::seed_from_u64(seed);
    let mut worst: f64 = 0.;
    for graph in [Graph::new("B"), Graph::new("B2")] {
        for model in ["poslog", "stab"] {
            let mut accepted = 0;
            let mut attempts = 0;
            while accepted < count {
                attempts += 1;
                if attempts > 10000 {
                    return Err("normalization rejection limit".into());
                }
                let mut t: Vec<[f64; 6]> = vec![[0.; 6]; graph.m()];
                for t in &mut t {
                    for v in t.iter_mut() {
                        *v = rng.random_range(-0.25..0.25);
                    }
                    for j in [0, 3] {
                        t[j] = rng.random_range(0.05..0.7)
                            * if rng.random_bool(0.5) { 1. } else { -1. };
                    }
                    t[5] = rng.random_range(0.8..1.6);
                }
                if t.iter()
                    .any(|t| [0, 1, 3, 4].iter().any(|&j| t[j].abs() < 1e-4))
                {
                    continue;
                }
                let before = evaluate(&t, &graph, model, &samples());
                if !before.finite || before.g > 0. {
                    continue;
                }
                let mapped = normalize(&t, &graph, model)?;
                let after = evaluate(&mapped, &graph, model, &samples());
                if !after.finite || after.g > 0. {
                    return Err("normalization lost feasibility".into());
                }
                for &i in &graph.exposed {
                    for (&a, &c) in before.y[i].iter().zip(&after.y[i]) {
                        worst = worst.max((a - c).abs() / a.abs().max(1.));
                    }
                }
                accepted += 1;
            }
        }
    }
    Ok(worst)
}
pub fn verify(checks: &Path, out: &Path) -> Result<bool> {
    let expected: Value = serde_json::from_reader(std::fs::File::open(checks)?)?;
    let mut reports = vec![];
    let mut check = |name: String, pass: bool, actual: Value| {
        println!("{} {name}: {actual}", if pass { "PASS" } else { "FAIL" });
        reports.push(json!({"name":name,"passed":pass,"actual":actual}));
    };
    for row in expected["bernstein"]
        .as_array()
        .ok_or("missing Bernstein checks")?
    {
        let dim = row["dimension"].as_u64().ok_or("missing dimension")? as usize;
        let bound = b::generate(
            b::parse(row["epsilon"].as_str().ok_or("missing epsilon")?),
            dim,
            "normalized",
            "corners-center",
        );
        let valid = b::verify_bound(&bound).is_ok();
        check(
            format!("Bernstein {} {} bound", dim, row["epsilon"]),
            valid,
            json!(valid),
        );
        for (k, v) in row.as_object().unwrap() {
            if k == "dimension" || k == "epsilon" {
                continue;
            }
            check(
                format!("Bernstein {} {} {k}", dim, row["epsilon"]),
                bound[k] == *v,
                bound[k].clone(),
            );
        }
    }
    let m = expected["dimension_table"]["m"]
        .as_u64()
        .ok_or("missing m")?;
    let o = expected["dimension_table"]["o"]
        .as_u64()
        .ok_or("missing o")?;
    let dims = json!([6 * m, 5 * m, 4 * m + 2 * o, 4 * m + o, 3 * m + 2 * o]);
    check(
        "dimension table".into(),
        dims == expected["dimension_table"]["expected"],
        dims,
    );
    let graph = Graph {
        name: "Example 1".into(),
        edges: serde_json::from_value(expected["example_graph"]["edges"].clone())?,
        exposed: serde_json::from_value(expected["example_graph"]["exposed"].clone())?,
    };
    let t: Vec<[f64; 6]> = serde_json::from_value(expected["example_parameters"].clone())?;
    let ev = evaluate(
        &t,
        &graph,
        "poslog",
        &[expected["example_input"]
            .as_f64()
            .ok_or("missing example input")?],
    );
    let tolerance = expected["tolerance"].as_f64().ok_or("missing tolerance")?;
    for (i, value) in expected["example1_outputs"]
        .as_array()
        .ok_or("missing outputs")?
        .iter()
        .enumerate()
    {
        let actual = ev.y[i][0];
        let wanted = value.as_f64().ok_or("bad expected output")?;
        check(
            format!("Example 1 output {}", i + 1),
            (actual - wanted).abs() <= tolerance,
            json!(actual),
        );
    }
    let mapped = normalize(&t, &graph, "poslog")?;
    for e in expected["example2_parameters"]
        .as_array()
        .ok_or("missing normalized parameters")?
    {
        let i = e["gate"].as_u64().unwrap() as usize;
        let j = e["slot"].as_u64().unwrap() as usize;
        let actual = mapped[i][j];
        let wanted = if let Some(s) = e["expected"].as_str() {
            use num_traits::ToPrimitive;
            b::parse(s).to_f64().unwrap()
        } else {
            e["expected"].as_f64().unwrap()
        };
        check(
            format!("Example 2 {}", e["name"].as_str().unwrap()),
            (actual - wanted).abs() <= tolerance,
            json!(actual),
        );
    }
    let alg = b::algebra();
    for (k, v) in expected["algebra"]
        .as_object()
        .ok_or("missing algebra checks")?
    {
        check(
            format!("Section 7 algebra {k}"),
            alg[k] == *v,
            alg[k].clone(),
        );
    }
    let random = &expected["normalization"];
    let worst = normalization_check(
        random["seed"].as_u64().unwrap(),
        random["per_graph_model"].as_u64().unwrap() as usize,
    )?;
    check(
        "random normalization output preservation".into(),
        worst <= tolerance,
        json!({"maximum_relative_error":worst,"per_graph_model":random["per_graph_model"]}),
    );
    let passed = reports.iter().all(|r| r["passed"] == true);
    atomic_json(
        out,
        &json!({"passed":passed,"checks":reports}),
    )?;
    Ok(passed)
}
