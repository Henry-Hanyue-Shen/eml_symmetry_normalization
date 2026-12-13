use crate::budget::{self as budget, Category::*};
use serde::{Deserialize, Serialize};
#[derive(Clone, Debug)]
pub struct Graph {
    pub name: String,
    pub edges: Vec<(isize, isize)>,
    pub exposed: Vec<usize>,
}
impl Graph {
    pub fn new(name: &str) -> Self {
        let (edges, exposed) = match name {
            "A" => (vec![(-1, -1), (-1, -1), (0, 1)], vec![2]),
            "B" | "B2" => (
                vec![(-1, -1), (-1, -1), (0, 0), (0, 1), (2, 3), (3, 1), (4, 5)],
                if name == "B" { vec![6] } else { vec![3, 6] },
            ),
            _ => panic!("unknown graph {name}"),
        };
        Self {
            name: name.into(),
            edges,
            exposed,
        }
    }
    pub fn m(&self) -> usize {
        self.edges.len()
    }
}
pub fn spec(problem: &str) -> (Graph, Vec<(usize, usize)>) {
    match problem {
        "P1" => (Graph::new("A"), vec![(2, 0), (2, 1)]),
        "P2" => (Graph::new("B"), vec![(6, 0), (6, 1)]),
        "P3" => (Graph::new("B2"), vec![(6, 0), (3, 1)]),
        "P4" => (Graph::new("B"), vec![(6, 0), (6, 1), (6, 2)]),
        _ => panic!("unknown problem"),
    }
}
pub fn reps(model: &str) -> &'static [&'static str] {
    if model == "poslog" {
        &["R0", "RX", "RXZ", "RXYZ"]
    } else {
        &["R0", "RX", "RXZ"]
    }
}
pub fn samples() -> Vec<f64> {
    let _scope = budget::scope(Other);
    budget::add(128, 0, 0); // two operations per generated sample; spacing is constant
    (0..64).map(|i| 0.5 + i as f64 * (2.0 / 63.0)).collect()
}
#[derive(Clone)]
pub struct Representation {
    pub graph: Graph,
    pub slots: Vec<(usize, usize)>,
    pub bounds: Vec<f64>,
}
impl Representation {
    pub fn new(graph: Graph, name: &str) -> Self {
        let mut slots = vec![];
        for i in 0..graph.m() {
            let s: &[usize] = match name {
                "R0" => &[0, 1, 2, 3, 4, 5],
                "RX" => &[0, 1, 3, 4, 5],
                "RXZ" | "RXYZ" if graph.exposed.contains(&i) => &[0, 1, 3, 4, 5],
                "RXZ" => &[6, 1, 4, 5],
                "RXYZ" => &[6, 1, 7],
                _ => panic!("unknown representation"),
            };
            slots.extend(s.iter().map(|&j| (i, j)));
        }
        let bounds = slots
            .iter()
            .map(|&(_, j)| if j >= 6 { std::f64::consts::PI } else { 3.0 })
            .collect();
        Self {
            graph,
            slots,
            bounds,
        }
    }
    pub fn decode(&self, x: &[f64]) -> Vec<[f64; 6]> {
        let _scope = budget::scope(Decode);
        assert_eq!(x.len(), self.slots.len());
        let mut t = vec![[0.; 6]; self.graph.m()];
        for (&v, &(i, j)) in x.iter().zip(&self.slots) {
            match j {
                6 => {
                    budget::add(0, 2, 0);
                    t[i][0] = v.cos();
                    t[i][3] = v.sin();
                }
                7 => {
                    budget::add(0, 2, 0);
                    t[i][4] = v.cos();
                    t[i][5] = v.sin();
                }
                _ => t[i][j] = v,
            }
        }
        t
    }
}
#[derive(Debug)]
pub struct Evaluation {
    pub y: Vec<Vec<f64>>,
    pub g: f64,
    pub finite: bool,
    pub overflow: bool,
}
pub fn evaluate(t: &[[f64; 6]], graph: &Graph, model: &str, x: &[f64]) -> Evaluation {
    let _scope = budget::scope(Model);
    assert!(model == "poslog" || model == "stab");
    assert_eq!(t.len(), graph.m());
    let mut y: Vec<Vec<f64>> = vec![];
    let mut g = f64::NEG_INFINITY;
    let mut finite = t.iter().flatten().all(|v| budget::is_finite(*v));
    let mut overflow = false;
    for (i, &(left, right)) in graph.edges.iter().enumerate() {
        let [a, b, c, d, e, f] = t[i];
        let mut row = Vec::with_capacity(x.len());
        for (k, &xk) in x.iter().enumerate() {
            let u = if left < 0 { xk } else { y[left as usize][k] };
            let v = if right < 0 { xk } else { y[right as usize][k] };
            budget::atom();
            budget::add(7, 1, 0); // affine arguments, exp, and final two products + sum
            let arg = b * u + c;
            let expo = arg.exp();
            overflow |= budget::is_finite(arg) && !budget::is_finite(expo);
            let z = e * v + f;
            let log = if model == "poslog" {
                budget::add(1, 1, 0); // constraint subtraction and logarithm
                let viol = f64::from_bits(1) - z;
                g = if budget::is_nan(g) || budget::is_nan(viol) {
                    f64::NAN
                } else {
                    budget::max(g, viol)
                };
                if budget::gt(z, 0.) {
                    z.ln()
                } else {
                    f64::MIN_POSITIVE.ln()
                }
            } else {
                let soft = if budget::is_nan(z) {
                    z
                } else {
                    budget::add(1, 2, 0);
                    budget::max(z, 0.) + (-z.abs()).exp().ln_1p()
                };
                budget::add(1, 1, 0);
                (soft + 1e-6).ln()
            };
            let value = a * expo + d * log;
            finite &= budget::is_finite(value);
            row.push(value);
        }
        y.push(row);
    }
    if model == "stab" {
        g = 0.
    } else if !finite || !budget::is_finite(g) {
        g = 1e100;
    }
    Evaluation {
        y,
        g,
        finite,
        overflow,
    }
}
pub fn normalize(t: &[[f64; 6]], graph: &Graph, model: &str) -> Result<Vec<[f64; 6]>, String> {
    let mut t = t.to_vec();
    for i in 0..graph.m() {
        t[i][0] *= t[i][2].exp();
        t[i][2] = 0.;
        if graph.exposed.contains(&i) {
            continue;
        }
        if model == "poslog" {
            let n = t[i][4].hypot(t[i][5]);
            if n == 0. || !n.is_finite() {
                return Err("Y requires finite nonzero pair".into());
            }
            let shift = -n.ln() * t[i][3];
            t[i][4] /= n;
            t[i][5] /= n;
            for (p, &(l, r)) in graph.edges.iter().enumerate() {
                if l == i as isize {
                    t[p][2] -= t[p][1] * shift;
                }
                if r == i as isize {
                    t[p][5] -= t[p][4] * shift;
                }
            }
        }
        let n = t[i][0].hypot(t[i][3]);
        if n == 0. || !n.is_finite() {
            return Err("Z requires finite nonzero pair".into());
        }
        t[i][0] /= n;
        t[i][3] /= n;
        for (p, &(l, r)) in graph.edges.iter().enumerate() {
            if l == i as isize {
                t[p][1] *= n;
            }
            if r == i as isize {
                t[p][4] *= n;
            }
        }
    }
    Ok(t)
}
pub fn objectives(t: &[[f64; 6]], problem: &str, model: &str) -> (Vec<f64>, Evaluation) {
    let _scope = budget::scope(Objectives);
    let (graph, terms) = spec(problem);
    let x = samples();
    let mut ev = evaluate(t, &graph, model, &x);
    let mut f: Vec<f64> = terms
        .iter()
        .map(|&(gate, target)| {
            budget::add(1 + 3 * 64, 0, 0); // mean, residual, square and sum
            match target {
                0 => budget::add(0, 64, 0),
                1 => budget::add(3 * 64, 0, 0),
                _ => budget::add(64, 64, 0),
            }
            ev.y[gate]
                .iter()
                .zip(&x)
                .map(|(&y, &x)| {
                    let target = match target {
                        0 => x.sqrt(),
                        1 => 1. / (1. + x * x),
                        _ => (2. * x).sin(),
                    };
                    (y - target).powi(2)
                })
                .sum::<f64>()
                / 64.
        })
        .collect();
    ev.finite &= f.iter().all(|v| budget::is_finite(*v));
    if !ev.finite {
        f.fill(1e6);
        if model == "poslog" {
            ev.g = 1e100;
        }
    }
    (f, ev)
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Individual {
    pub x: Vec<f64>,
    pub f: Vec<f64>,
    pub g: f64,
    pub numeric_ok: bool,
    pub overflow: bool,
    #[serde(skip)]
    pub fit: Vec<f64>,
    #[serde(skip)]
    pub crowding: f64,
}
pub fn individual(
    x: Vec<f64>,
    rep: &Representation,
    problem: &str,
    model: &str,
    alg: &str,
) -> Individual {
    let _scope = budget::scope(Objectives);
    let (f, ev) = objectives(&rep.decode(&x), problem, model);
    let fit = if model == "poslog" && alg == "moead" && budget::gt(ev.g, 0.) {
        budget::add(2, 0, 0); // one penalty scalar, copied to each objective
        vec![1e6 * (1. + ev.g); f.len()]
    } else {
        f.clone()
    };
    Individual {
        x,
        f,
        g: ev.g,
        numeric_ok: ev.finite,
        overflow: ev.overflow,
        fit,
        crowding: 0.,
    }
}
