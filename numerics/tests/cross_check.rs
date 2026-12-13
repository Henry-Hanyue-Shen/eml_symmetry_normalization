use eml_symmetry_normalization::{bernstein as b, metrics::*, model::*, optim, run, verify};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha8Rng;
use serde_json::Value;
use std::sync::OnceLock;
fn fixture() -> Option<&'static Value> {
    static DATA: OnceLock<Option<Value>> = OnceLock::new();
    DATA.get_or_init(|| {
        let path = std::env::var_os("EML_PYTHON_FIXTURE")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| std::path::PathBuf::from("../data/original_runs/python_fixture.json"));
        if !path.exists() {
            eprintln!("SKIP Python fixture comparison: extract data/original_runs.tar.gz into data/ or set EML_PYTHON_FIXTURE.");
            return None;
        }
        Some(serde_json::from_str(&std::fs::read_to_string(path).expect("read Python fixture")).expect("parse Python fixture"))
    }).as_ref()
}
fn float(v: &Value) -> f64 {
    v.as_f64()
        .unwrap_or_else(|| v.as_str().unwrap().parse().unwrap())
}
fn vecf(v: &Value) -> Vec<f64> {
    v.as_array().unwrap().iter().map(float).collect()
}
fn matrix(v: &Value) -> Vec<Vec<f64>> {
    v.as_array().unwrap().iter().map(vecf).collect()
}
fn theta(v: &Value) -> Vec<[f64; 6]> {
    matrix(v)
        .into_iter()
        .map(|v| v.try_into().unwrap())
        .collect()
}
fn close(a: f64, b: f64) {
    assert!(
        a == b || (a.is_nan() && b.is_nan()) || (a - b).abs() <= 1e-12 * b.abs().max(1.),
        "{a:.17e} != {b:.17e}; scaled error {}",
        (a - b).abs() / b.abs().max(1.)
    );
}
fn close_vec(a: &[f64], b: &[f64]) {
    assert_eq!(a.len(), b.len());
    for (&a, &b) in a.iter().zip(b) {
        close(a, b)
    }
}
#[test]
fn python_outputs_normalization_and_objectives() {
    let Some(data) = fixture() else { return; };
    for c in data["cases"].as_array().unwrap() {
        let g = Graph::new(c["graph"].as_str().unwrap());
        let model = c["model"].as_str().unwrap();
        let t = theta(&c["theta"]);
        let ev = evaluate(&t, &g, model, &samples());
        assert!(ev.finite);
        close(ev.g, float(&c["g"]));
        for (a, b) in ev.y.iter().zip(matrix(&c["y"])) {
            close_vec(a, &b);
        }
        let n = normalize(&t, &g, model).unwrap();
        for (a, b) in n.iter().zip(theta(&c["normalized"])) {
            close_vec(a, &b);
        }
        let after = evaluate(&n, &g, model, &samples());
        assert!(after.finite && after.g <= 0.);
        for &i in &g.exposed {
            close_vec(&ev.y[i], &after.y[i]);
        }
        for (p, f) in c["objectives"].as_object().unwrap() {
            close_vec(&objectives(&t, p, model).0, &vecf(f));
        }
    }
}
#[test]
fn python_decode_and_objective_paths() {
    let Some(data) = fixture() else { return; };
    for c in data["decoded"].as_array().unwrap() {
        let model = c["model"].as_str().unwrap();
        let p = c["problem"].as_str().unwrap();
        let r = Representation::new(spec(p).0, c["rep"].as_str().unwrap());
        let x = vecf(&c["x"]);
        let t = r.decode(&x);
        for (a, b) in t.iter().zip(theta(&c["theta"])) {
            close_vec(a, &b);
        }
        for alg in ["nsga2", "moead"] {
            let ind = individual(x.clone(), &r, p, model, alg);
            close_vec(&ind.f, &vecf(&c["f"]));
            close(ind.g, float(&c["g"]));
            assert_eq!(ind.numeric_ok, c["finite"].as_bool().unwrap());
            assert_eq!(ind.overflow, c["overflow"].as_bool().unwrap());
            close_vec(&ind.fit, &vecf(&c["fit"][alg]));
        }
    }
}
#[test]
fn python_directions_variation_survival_metrics_and_statistics() {
    let Some(data) = fixture() else { return; };
    for m in [2, 3] {
        assert_eq!(
            optim::directions(m),
            matrix(&data["directions"][m.to_string()])
        );
    }
    for c in data["sbx"].as_array().unwrap() {
        let (a, b) = optim::sbx_values(
            float(&c["a"]),
            float(&c["b"]),
            float(&c["bound"]),
            float(&c["eta"]),
            float(&c["u"]),
            c["swap"].as_bool().unwrap(),
        );
        close_vec(&[a, b], &vecf(&c["expected"]));
    }
    for c in data["pm"].as_array().unwrap() {
        close(
            optim::pm_value(float(&c["x"]), float(&c["bound"]), float(&c["u"])),
            float(&c["expected"]),
        );
    }
    for c in data["metrics"].as_array().unwrap() {
        let f = matrix(&c["f"]);
        let m = f[0].len();
        let (hv, igd) = indicators(&f, &vec![0.; m], &vec![1.; m], &matrix(&c["reference"]));
        close(hv, float(&c["hv"]));
        close(igd, float(&c["igd"]));
        close_vec(&crowding(&f), &vecf(&c["crowding"]));
        let expected: Vec<Vec<usize>> = serde_json::from_value(c["fronts"].clone()).unwrap();
        assert_eq!(fronts(&f), expected);
    }
    for c in data["statistics"].as_array().unwrap() {
        let x = vecf(&c["x"]);
        let y = vecf(&c["y"]);
        let (u, p, _) = mann_whitney(&x, &y);
        close(u, float(&c["u"]));
        close(p, float(&c["p"]));
        close_vec(&quartiles(&x), &vecf(&c["quartiles"]));
    }
}
#[test]
fn dimensions_decode_and_random_normalization() {
    let mut rng = ChaCha8Rng::seed_from_u64(4);
    for name in ["A", "B", "B2"] {
        let g = Graph::new(name);
        let m = g.m();
        let o = g.exposed.len();
        for (rep, dim) in
            ["R0", "RX", "RXZ", "RXYZ"]
                .into_iter()
                .zip([6 * m, 5 * m, 4 * m + o, 3 * m + 2 * o])
        {
            let r = Representation::new(g.clone(), rep);
            assert_eq!(r.bounds.len(), dim);
            for _ in 0..200 {
                let x: Vec<_> = r.bounds.iter().map(|&b| rng.random_range(-b..b)).collect();
                let t = r.decode(&x);
                for (i, t) in t.iter().enumerate() {
                    if rep != "R0" {
                        assert_eq!(t[2], 0.);
                    }
                    if ["RXZ", "RXYZ"].contains(&rep) && !g.exposed.contains(&i) {
                        close(t[0] * t[0] + t[3] * t[3], 1.);
                        if rep == "RXYZ" {
                            close(t[4] * t[4] + t[5] * t[5], 1.);
                        }
                    }
                }
            }
        }
    }
    assert!(verify::normalization_check(20261213, 200).unwrap() < 1e-12);
}
#[test]
fn constraints_overflow_and_edge_corrections() {
    let g = Graph::new("A");
    let mut t = vec![[0.; 6]; 3];
    for a in &mut t {
        a[5] = 1e-9;
    }
    assert!(evaluate(&t, &g, "poslog", &samples()).g <= 0.);
    for a in &mut t {
        a[5] = 0.;
    }
    assert!(evaluate(&t, &g, "poslog", &samples()).g > 0.);
    for a in &mut t {
        a[5] = f64::from_bits(1);
    }
    assert!(evaluate(&t, &g, "poslog", &samples()).g <= 0.);
    t[0] = [1., 1000., 0., 0., 0., 1.];
    for m in ["poslog", "stab"] {
        let (f, e) = objectives(&t, "P1", m);
        assert!(!e.finite && e.overflow);
        assert_eq!(f, vec![1e6; 2]);
        assert_eq!(e.g, if m == "poslog" { 1e100 } else { 0. });
    }
    let b = Graph::new("B");
    assert!(b.edges.iter().any(|&(l, r)| l >= 0 && l == r));
    let mut reachable = std::collections::BTreeSet::from([6]);
    for i in (0..7).rev() {
        if reachable.contains(&i) {
            for child in [b.edges[i].0, b.edges[i].1] {
                if child >= 0 {
                    reachable.insert(child as usize);
                }
            }
        }
    }
    assert_eq!(reachable.len(), 7);
    assert!(normalize(&vec![[0.; 6]; 7], &b, "poslog").is_err());
    assert!(optim::tchebycheff(&[f64::INFINITY, 1.], &[0., 1.], &[0., 0.]).is_nan());
}
#[test]
fn metrics_edge_cases() {
    close_vec(&holm(&[0.01, 0.04, 0.03]), &[0.03, 0.06, 0.06]);
    assert_eq!(quartiles(&[f64::INFINITY; 2]), [f64::INFINITY; 3]);
    let f = nondominated(vec![vec![0., 1.], vec![1., 0.], vec![1., 1.], vec![0., 1.]]);
    assert_eq!(f, vec![vec![0., 1.], vec![1., 0.]]);
    let (h, i) = indicators(&f, &[0., 0.], &[1., 1.], &f);
    close(h, 0.21);
    assert_eq!(i, 0.);
    assert_eq!(
        indicators(&[], &[0., 0.], &[1., 1.], &f),
        (0., f64::INFINITY)
    );
    close(
        indicators(&[vec![-1., -1.]], &[0., 0.], &[1., 1.], &f).0,
        1.21,
    );
    assert_eq!(mann_whitney(&[1., 1.], &[1., 1.]), (2., 1., 0.5));
    assert_eq!(crowding(&vec![vec![1., 1.]; 3]), vec![0.; 3]);
}
#[test]
fn bernstein_exact_and_corrupt_witnesses() {
    let expected: Value =
        serde_json::from_str(include_str!("fixtures/bernstein_expected.json")).unwrap();
    assert_eq!(b::algebra(), expected["algebra"]);
    for (dim, key) in [(1, "normalized"), (2, "two_dimensional")] {
        for e in expected[key].as_array().unwrap() {
            let mut c = b::generate(
                b::parse(e["epsilon"].as_str().unwrap()),
                dim,
                "normalized",
                "corners-center",
            );
            c["verification"] = b::verify_bound(&c).unwrap();
            let mut short = c.clone();
            short.as_object_mut().unwrap().remove("leaves");
            short.as_object_mut().unwrap().remove("history");
            assert_eq!(short, *e);
            if e["epsilon"] == "1/100" {
                for kind in 0..5 {
                    let mut bad = c.clone();
                    match kind {
                        0 => bad["leaves"][0]["lower"] = serde_json::json!("-999/1"),
                        1 => {
                            bad["history"][0]["children"][1] =
                                bad["history"][0]["children"][0].clone()
                        }
                        2 => bad["gap"] = serde_json::json!("0/1"),
                        3 => bad["candidate_aq"][0] = serde_json::json!("10/1"),
                        _ => {
                            let last = bad["leaves"].as_array_mut().unwrap().pop().unwrap();
                            bad["leaves"][0] = last;
                        }
                    }
                    assert!(b::verify_bound(&bad).is_err());
                }
            }
        }
    }
}
#[test]
fn run_archive_resume_and_analysis() {
    let out = std::env::temp_dir().join(format!(
        "eml-rust-test-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&out).unwrap();
    let raw = out.join("raw");
    for model in ["poslog", "stab"] {
        for alg in ["nsga2", "moead"] {
            let c = run::Config {
                model: model.into(),
                problem: "P1".into(),
                rep: "R0".into(),
                alg: alg.into(),
                seed: 0,
                generations: 2,
            };
            let (p, skipped, _) = run::run_one(&c, &raw).unwrap();
            assert!(!skipped);
            let r = run::read(&p).unwrap();
            assert_eq!(r.n_eval, 200);
            let rep = Representation::new(Graph::new("A"), "R0");
            for ind in &r.population {
                let f = individual(ind.x.clone(), &rep, "P1", model, alg);
                assert_eq!(f.f, ind.f);
                assert_eq!(f.g, ind.g);
            }
            let before = std::fs::metadata(&p).unwrap().modified().unwrap();
            assert!(run::run_one(&c, &raw).unwrap().1);
            assert_eq!(before, std::fs::metadata(&p).unwrap().modified().unwrap());
        }
    }
    let report = eml_symmetry_normalization::analysis::analyze(&raw, &out.join("analysis")).unwrap();
    assert_eq!(report["runs"], 4);
    assert_eq!(report["missing_runs"].as_array().unwrap().len(), 52);
    std::fs::remove_dir_all(out).unwrap();
}
