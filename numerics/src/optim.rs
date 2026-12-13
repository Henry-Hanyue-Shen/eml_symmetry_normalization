//! Behavioral port of pymoo 0.6.2 operators; see PORTING_NOTES.md and NOTICE.
use crate::{
    budget::{self as budget, Category::*},
    metrics,
    model::Individual,
};
use rand::{seq::SliceRandom, Rng};
pub fn directions(m: usize) -> Vec<Vec<f64>> {
    let _scope = budget::scope(SelectionSurvival);
    let mut out = vec![];
    if m == 2 {
        for i in 0..=99 {
            budget::add(2, 0, 0);
            out.push(vec![i as f64 / 99., (99 - i) as f64 / 99.]);
        }
    } else {
        for i in 0..=12 {
            for j in 0..=12 - i {
                budget::add(3, 0, 0);
                out.push(vec![
                    i as f64 / 12.,
                    j as f64 / 12.,
                    (12 - i - j) as f64 / 12.,
                ]);
            }
        }
    }
    out
}
pub fn neighbors(d: &[Vec<f64>]) -> Vec<Vec<usize>> {
    let _scope = budget::scope(SelectionSurvival);
    d.iter()
        .map(|p| {
            let mut ids: Vec<_> = (0..d.len()).collect();
            let distance = |i: usize| {
                budget::add(3 * p.len() as u64, 1, 0);
                d[i].iter()
                    .zip(p)
                    .map(|(a, b)| (a - b).powi(2))
                    .sum::<f64>()
                    .sqrt()
            };
            ids.sort_by(|&a, &b| budget::cmp(distance(a), distance(b)).then(a.cmp(&b)));
            ids.truncate(20);
            ids
        })
        .collect()
}
pub fn sbx_values(p1: f64, p2: f64, bound: f64, eta: f64, u: f64, swap: bool) -> (f64, f64) {
    let _scope = budget::scope(Variation);
    budget::add(1, 0, 0);
    if budget::le((p1 - p2).abs(), 1e-14) {
        return (p1, p2);
    }
    let y1 = budget::min(p1, p2);
    let y2 = budget::max(p1, p2);
    budget::add(1, 0, 0);
    let delta = y2 - y1;
    let beta = |b: f64| {
        budget::add(3, 1, 0); // eta+1, alpha subtraction, reciprocal test
        let alpha = 2. - b.powf(-(eta + 1.));
        if budget::le(u, 1. / alpha) {
            budget::add(3, 1, 0);
            (u * alpha).powf(1. / (eta + 1.))
        } else {
            budget::add(5, 1, 0);
            (1. / (2. - u * alpha)).powf(1. / (eta + 1.))
        }
    };
    budget::add(16, 0, 0); // two beta arguments (4 each), two child expressions (4 each)
    let c1 = budget::clamp(
        0.5 * (y1 + y2 - beta(1. + 2. * (y1 + bound) / delta) * delta),
        -bound,
        bound,
    );
    let c2 = budget::clamp(
        0.5 * (y1 + y2 + beta(1. + 2. * (bound - y2) / delta) * delta),
        -bound,
        bound,
    );
    if swap {
        (c2, c1)
    } else {
        (c1, c2)
    }
}
pub fn pm_value(x: f64, bound: f64, u: f64) -> f64 {
    let _scope = budget::scope(Variation);
    let delta = if budget::le(u, 0.5) {
        budget::add(10, 2, 0);
        (2. * u + (1. - 2. * u) * (1. - (x + bound) / (2. * bound)).powf(21.)).powf(1. / 21.) - 1.
    } else {
        budget::add(11, 2, 0);
        1. - (2. * (1. - u) + 2. * (u - 0.5) * (1. - (bound - x) / (2. * bound)).powf(21.))
            .powf(1. / 21.)
    };
    budget::add(3, 0, 0);
    budget::clamp(x + delta * 2. * bound, -bound, bound)
}
pub fn variation(
    a: &[f64],
    b: &[f64],
    bounds: &[f64],
    moead: bool,
    rng: &mut impl Rng,
) -> (Vec<f64>, Vec<f64>) {
    let _scope = budget::scope(Variation);
    let mut c = a.to_vec();
    let mut d = b.to_vec();
    if budget::lt(budget::random(rng), if moead { 1. } else { 0.9 }) {
        for j in 0..a.len() {
            if budget::lt(budget::random(rng), 0.5) {
                (c[j], d[j]) = sbx_values(
                    a[j],
                    b[j],
                    bounds[j],
                    if moead { 20. } else { 15. },
                    budget::random(rng),
                    budget::coin(rng),
                );
            }
        }
    }
    for child in [&mut c, &mut d] {
        if budget::le(budget::random(rng), 0.9) {
            for j in 0..a.len() {
                budget::add(1, 0, 0);
                if budget::lt(budget::random(rng), budget::min(1. / a.len() as f64, 0.5)) {
                    child[j] = pm_value(child[j], bounds[j], budget::random(rng));
                }
            }
        }
    }
    (c, d)
}
pub fn duplicate(x: &[f64], y: &[f64]) -> bool {
    let _scope = budget::scope(Variation);
    budget::add(3 * x.len() as u64, 1, 1);
    x.iter()
        .zip(y)
        .map(|(a, b)| (a - b).powi(2))
        .sum::<f64>()
        .sqrt()
        <= 1e-16
}
pub fn survival(mut pop: Vec<Individual>, n: usize, rng: &mut impl Rng) -> Vec<Individual> {
    let _scope = budget::scope(SelectionSurvival);
    let feasible: Vec<_> = (0..pop.len())
        .filter(|&i| budget::le(pop[i].g, 0.))
        .collect();
    let f: Vec<_> = feasible.iter().map(|&i| pop[i].fit.clone()).collect();
    let mut selected = vec![];
    for front in metrics::fronts(&f) {
        let cd = metrics::crowding(&front.iter().map(|&i| f[i].clone()).collect::<Vec<_>>());
        let mut ids = vec![];
        for (&i, &c) in front.iter().zip(&cd) {
            let id = feasible[i];
            pop[id].crowding = c;
            ids.push(id);
        }
        if selected.len() + ids.len() > n {
            ids.shuffle(rng);
            ids.sort_by(|&a, &b| budget::cmp(pop[b].crowding, pop[a].crowding));
            ids.truncate(n - selected.len());
        }
        selected.extend(ids);
        if selected.len() == n {
            break;
        }
    }
    if selected.len() < n {
        let mut infeas: Vec<_> = (0..pop.len())
            .filter(|&i| budget::gt(pop[i].g, 0.))
            .collect();
        infeas.sort_by(|&a, &b| budget::cmp(pop[a].g, pop[b].g));
        selected.extend(infeas.into_iter().take(n - selected.len()));
    }
    selected.into_iter().map(|i| pop[i].clone()).collect()
}
pub fn tournament(pop: &[Individual], a: usize, b: usize, rng: &mut impl Rng) -> usize {
    let _scope = budget::scope(SelectionSurvival);
    let (x, y) = (&pop[a], &pop[b]);
    let ord = if budget::gt(x.g, 0.) || budget::gt(y.g, 0.) {
        budget::cmp(budget::max(x.g, 0.), budget::max(y.g, 0.)).reverse()
    } else if metrics::dominates(&x.fit, &y.fit) {
        std::cmp::Ordering::Greater
    } else if metrics::dominates(&y.fit, &x.fit) {
        std::cmp::Ordering::Less
    } else {
        budget::cmp(x.crowding, y.crowding)
    };
    match ord {
        std::cmp::Ordering::Greater => a,
        std::cmp::Ordering::Less => b,
        _ => {
            if budget::coin(rng) {
                a
            } else {
                b
            }
        }
    }
}
pub fn offspring(
    pop: &[Individual],
    bounds: &[f64],
    requested: usize,
    rng: &mut impl Rng,
) -> Vec<Vec<f64>> {
    let n = pop.len();
    let mut off: Vec<Vec<f64>> = vec![];
    for _ in 0..100 {
        let matings = (requested - off.len()).div_ceil(2);
        if matings == 0 {
            break;
        }
        let mut perm = vec![];
        while perm.len() < 4 * matings {
            let mut p: Vec<_> = (0..n).collect();
            p.shuffle(rng);
            perm.extend(p);
        }
        let mut first = vec![];
        let mut second = vec![];
        for k in 0..matings {
            let a = tournament(pop, perm[4 * k], perm[4 * k + 1], rng);
            let b = tournament(pop, perm[4 * k + 2], perm[4 * k + 3], rng);
            let (c, d) = variation(&pop[a].x, &pop[b].x, bounds, false, rng);
            first.push(c);
            second.push(d);
        }
        first.extend(second);
        let mut unique: Vec<Vec<f64>> = vec![];
        for x in first {
            if !unique.iter().any(|y| duplicate(&x, y)) {
                unique.push(x);
            }
        }
        for x in unique {
            if off.len() == requested {
                break;
            }
            if !pop.iter().any(|y| duplicate(&x, &y.x)) && !off.iter().any(|y| duplicate(&x, y)) {
                off.push(x);
            }
        }
    }
    off
}
pub fn tchebycheff(f: &[f64], w: &[f64], ideal: &[f64]) -> f64 {
    let _scope = budget::scope(SelectionSurvival);
    budget::add(2 * f.len() as u64, 0, 0);
    f.iter()
        .zip(w)
        .zip(ideal)
        .map(|((&f, &w), &z)| (f - z).abs() * w)
        .fold(0., |a, b| {
            if budget::is_nan(a) || budget::is_nan(b) {
                f64::NAN
            } else {
                budget::max(a, b)
            }
        })
}
