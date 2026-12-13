use crate::budget::{self as budget, Category::*};
use libm::erfc;
pub fn dominates(a: &[f64], b: &[f64]) -> bool {
    let _scope = budget::scope(SelectionSurvival);
    a.iter().zip(b).all(|(x, y)| budget::le(*x, *y))
        && a.iter().zip(b).any(|(x, y)| budget::lt(*x, *y))
}
pub fn nondominated(mut f: Vec<Vec<f64>>) -> Vec<Vec<f64>> {
    f.sort_by(|a, b| a.partial_cmp(b).unwrap());
    f.dedup();
    let mut out: Vec<Vec<f64>> = vec![];
    for p in f {
        if !out.iter().any(|q| dominates(q, &p)) {
            out.retain(|q| !dominates(&p, q));
            out.push(p);
        }
    }
    out
}
pub fn fronts(f: &[Vec<f64>]) -> Vec<Vec<usize>> {
    let n = f.len();
    let mut counts = vec![0; n];
    let mut dom = vec![vec![]; n];
    for i in 0..n {
        for j in i + 1..n {
            if dominates(&f[i], &f[j]) {
                dom[i].push(j);
                counts[j] += 1;
            } else if dominates(&f[j], &f[i]) {
                dom[j].push(i);
                counts[i] += 1;
            }
        }
    }
    let mut now: Vec<_> = (0..n).filter(|&i| counts[i] == 0).collect();
    let mut result = vec![];
    while !now.is_empty() {
        now.sort_unstable();
        let mut next = vec![];
        for &i in &now {
            for &j in &dom[i] {
                counts[j] -= 1;
                if counts[j] == 0 {
                    next.push(j);
                }
            }
        }
        result.push(now);
        now = next;
    }
    result
}
pub fn crowding(f: &[Vec<f64>]) -> Vec<f64> {
    let _scope = budget::scope(SelectionSurvival);
    let n = f.len();
    if n <= 2 {
        return vec![f64::INFINITY; n];
    }
    let m = f[0].len();
    let mut cd = vec![0.; n];
    for j in 0..m {
        let mut order: Vec<_> = (0..n).collect();
        order.sort_by(|&a, &b| budget::cmp(f[a][j], f[b][j]));
        budget::add(1, 0, 0);
        let range = f[order[n - 1]][j] - f[order[0]][j];
        if budget::eq(range, 0.) {
            continue;
        }
        cd[order[0]] = f64::INFINITY;
        cd[order[n - 1]] = f64::INFINITY;
        for k in 1..n - 1 {
            budget::add(4, 0, 0);
            cd[order[k]] += (f[order[k + 1]][j] - f[order[k - 1]][j]) / range / m as f64;
        }
    }
    cd
}
/// Exact rectangle/box union by dimension sweep (floating-point arithmetic).
pub fn hypervolume(f: &[Vec<f64>], reference: f64) -> f64 {
    if f.is_empty() {
        return 0.;
    }
    let d = f[0].len();
    if d == 1 {
        return (reference - f.iter().map(|p| p[0]).fold(reference, f64::min)).max(0.);
    }
    let mut f = f.to_vec();
    f.sort_by(|a, b| a[0].total_cmp(&b[0]));
    let mut active = vec![];
    let mut volume = 0.;
    for i in 0..f.len() {
        active.push(f[i][1..].to_vec());
        let end = if i + 1 < f.len() {
            f[i + 1][0].min(reference)
        } else {
            reference
        };
        let width = (end - f[i][0]).max(0.);
        if width > 0. {
            volume += width * hypervolume(&active, reference);
        }
    }
    volume
}
pub fn indicators(
    front: &[Vec<f64>],
    ideal: &[f64],
    scale: &[f64],
    reference: &[Vec<f64>],
) -> (f64, f64) {
    if reference.is_empty() {
        return (f64::NAN, f64::NAN);
    }
    if front.is_empty() {
        return (0., f64::INFINITY);
    }
    let norm: Vec<Vec<f64>> = front
        .iter()
        .map(|p| {
            p.iter()
                .enumerate()
                .map(|(j, v)| (v - ideal[j]) / scale[j])
                .collect()
        })
        .collect();
    let clip: Vec<Vec<f64>> = norm
        .iter()
        .map(|p| p.iter().map(|v| v.clamp(0., 1.1)).collect())
        .collect();
    let hv = hypervolume(&nondominated(clip), 1.1);
    let igd = reference
        .iter()
        .map(|r| {
            norm.iter()
                .map(|p| {
                    p.iter()
                        .zip(r)
                        .map(|(p, r)| (p - r).max(0.).powi(2))
                        .sum::<f64>()
                        .sqrt()
                })
                .fold(f64::INFINITY, f64::min)
        })
        .sum::<f64>()
        / reference.len() as f64;
    (hv, igd)
}
pub fn quartiles(v: &[f64]) -> [f64; 3] {
    if v.is_empty() || v.iter().any(|x| x.is_nan()) {
        return [f64::NAN; 3];
    }
    let mut v = v.to_vec();
    v.sort_by(f64::total_cmp);
    [0.25, 0.5, 0.75].map(|q| {
        let t = q * (v.len() - 1) as f64;
        let a = v[t.floor() as usize];
        let b = v[t.ceil() as usize];
        if a == b || t.fract() == 0. {
            a
        } else if b == f64::INFINITY {
            b
        } else {
            a + t.fract() * (b - a)
        }
    })
}
pub fn mann_whitney(x: &[f64], y: &[f64]) -> (f64, f64, f64) {
    if x.is_empty() || y.is_empty() || x.iter().chain(y).any(|v| v.is_nan()) {
        return (f64::NAN, f64::NAN, f64::NAN);
    }
    let u = x
        .iter()
        .map(|a| {
            y.iter()
                .map(|b| {
                    if a > b {
                        1.
                    } else if a == b {
                        0.5
                    } else {
                        0.
                    }
                })
                .sum::<f64>()
        })
        .sum::<f64>();
    let n = x.len() as f64;
    let m = y.len() as f64;
    let mut all = [x, y].concat();
    all.sort_by(f64::total_cmp);
    let mut tie = 0.;
    let mut i = 0;
    while i < all.len() {
        let mut j = i + 1;
        while j < all.len() && all[j] == all[i] {
            j += 1;
        }
        let t = (j - i) as f64;
        tie += t * t * t - t;
        i = j;
    }
    let sigma = (n * m / 12. * (n + m + 1. - tie / ((n + m) * (n + m - 1.)))).sqrt();
    let numerator = u.max(n * m - u) - n * m / 2. - 0.5;
    let p = if sigma == 0. {
        1.
    } else {
        erfc(numerator / sigma / std::f64::consts::SQRT_2).min(1.)
    };
    (u, p, u / (n * m))
}
pub fn holm(p: &[f64]) -> Vec<f64> {
    let mut out = vec![f64::NAN; p.len()];
    let mut ids: Vec<_> = (0..p.len()).filter(|&i| p[i].is_finite()).collect();
    ids.sort_by(|&a, &b| p[a].total_cmp(&p[b]));
    let mut prior: f64 = 0.;
    for (k, &i) in ids.iter().enumerate() {
        prior = prior.max(p[i] * (ids.len() - k) as f64).min(1.);
        out[i] = prior;
    }
    out
}
