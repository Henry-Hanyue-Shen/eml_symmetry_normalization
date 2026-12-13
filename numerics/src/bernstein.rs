use crate::run::{atomic_json, Result};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde_json::{json, Value};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet, BinaryHeap},
    path::Path,
};
pub type Q = BigRational;
pub fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}
pub fn parse(s: &str) -> Q {
    let (n, d) = s.split_once('/').unwrap_or((s, "1"));
    Q::new(n.parse::<BigInt>().unwrap(), d.parse::<BigInt>().unwrap())
}
pub fn text(q: &Q) -> String {
    format!("{}/{}", q.numer(), q.denom())
}
fn js(q: &Q) -> Value {
    json!(text(q))
}
fn qs(v: &Value) -> Q {
    parse(v.as_str().unwrap())
}
fn comb(n: usize, k: usize) -> i64 {
    if k > n {
        return 0;
    }
    let mut c = 1;
    for i in 0..k {
        c = c * (n - i) as i64 / (i + 1) as i64;
    }
    c
}
pub fn phi(y: &Q) -> Q {
    (y * y - Q::one()).pow(2) + y / q(10, 1)
}
fn powers(lo: &Q, hi: &Q, n: usize) -> Vec<Q> {
    (0..=n)
        .map(|k| q(comb(n, k), 1) * lo.pow((n - k) as i32) * (hi - lo).pow(k as i32))
        .collect()
}
fn power_coefficients(bounds: &[[Q; 2]]) -> Vec<Q> {
    let dim = bounds.len();
    let mut p = vec![Q::zero(); if dim == 1 { 5 } else { 25 }];
    for (n, c) in [(0, q(1, 1)), (1, q(1, 10)), (2, q(-2, 1)), (4, q(1, 1))] {
        let a = powers(&bounds[0][0], &bounds[0][1], n);
        if dim == 1 {
            for i in 0..=n {
                p[i] += &c * &a[i];
            }
        } else {
            let b = powers(&bounds[1][0], &bounds[1][1], n);
            for i in 0..=n {
                for j in 0..=n {
                    p[i * 5 + j] += &c * &a[i] * &b[j];
                }
            }
        }
    }
    p
}
fn to_bernstein(bounds: &[[Q; 2]]) -> Vec<Q> {
    let p = power_coefficients(bounds);
    if bounds.len() == 1 {
        (0..5)
            .map(|i| (0..=i).map(|k| &p[k] * q(comb(i, k), comb(4, k))).sum())
            .collect()
    } else {
        let mut b = vec![Q::zero(); 25];
        for i in 0..5 {
            for j in 0..5 {
                for k in 0..=i {
                    for l in 0..=j {
                        b[i * 5 + j] +=
                            &p[k * 5 + l] * q(comb(i, k), comb(4, k)) * q(comb(j, l), comb(4, l));
                    }
                }
            }
        }
        b
    }
}
fn split(b: &[Q]) -> (Vec<Q>, Vec<Q>) {
    let mut level = b.to_vec();
    let mut left = vec![level[0].clone()];
    let mut right = vec![level[4].clone()];
    while level.len() > 1 {
        level = level
            .windows(2)
            .map(|p| (&p[0] + &p[1]) / q(2, 1))
            .collect();
        left.push(level[0].clone());
        right.push(level.last().unwrap().clone());
    }
    right.reverse();
    (left, right)
}
fn split_tensor(b: &[Q], axis: usize) -> (Vec<Q>, Vec<Q>) {
    let mut left = vec![Q::zero(); 25];
    let mut right = left.clone();
    for k in 0..5 {
        let ids: Vec<_> = (0..5)
            .map(|i| if axis == 0 { i * 5 + k } else { k * 5 + i })
            .collect();
        let (a, c) = split(&ids.iter().map(|&i| b[i].clone()).collect::<Vec<_>>());
        for j in 0..5 {
            left[ids[j]] = a[j].clone();
            right[ids[j]] = c[j].clone();
        }
    }
    (left, right)
}
#[derive(Clone, Eq, PartialEq)]
struct Leaf {
    id: usize,
    bounds: Vec<[Q; 2]>,
    b: Vec<Q>,
    lower: Q,
}
impl Ord for Leaf {
    fn cmp(&self, other: &Self) -> Ordering {
        other.lower.cmp(&self.lower).then(other.id.cmp(&self.id))
    }
}
impl PartialOrd for Leaf {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
fn insert(
    queue: &mut BinaryHeap<Leaf>,
    id: usize,
    bounds: Vec<[Q; 2]>,
    b: Vec<Q>,
    inc: &mut Option<(Q, Vec<Q>)>,
    sample: &str,
) {
    let lower = b.iter().min().unwrap().clone();
    let a = &bounds[0];
    let am = (&a[0] + &a[1]) / q(2, 1);
    let points: Vec<Vec<Q>> = if bounds.len() == 1 {
        vec![vec![a[0].clone()], vec![am], vec![a[1].clone()]]
    } else {
        let c = &bounds[1];
        let cm = (&c[0] + &c[1]) / q(2, 1);
        if sample == "nine-grid" {
            let mut points = vec![];
            for x in [&a[0], &am, &a[1]] {
                for y in [&c[0], &cm, &c[1]] {
                    points.push(vec![x.clone(), y.clone()]);
                }
            }
            points
        } else {
            vec![
                vec![a[0].clone(), c[0].clone()],
                vec![a[0].clone(), c[1].clone()],
                vec![a[1].clone(), c[0].clone()],
                vec![a[1].clone(), c[1].clone()],
                vec![am, cm],
            ]
        }
    };
    for point in points {
        let y = point.iter().cloned().product::<Q>();
        let v = phi(&y);
        if inc.as_ref().is_none_or(|(old, _)| v < *old) {
            *inc = Some((v, point));
        }
    }
    queue.push(Leaf {
        id,
        bounds,
        b,
        lower,
    });
}
const RED_RULE:&str="Split lowest lower bound; insertion ID breaks ties; midpoint split; left child inserted first; evaluate lo, midpoint, hi and retain first strict improvement; retain all terminal leaves; stop gap <= epsilon.";
const TENSOR_RULE:&str="Split lowest lower bound; insertion ID breaks ties; bisect longest side at midpoint (normalized divides a-width by initial width 2); tie chooses a; lower-coordinate child first; retain first strict incumbent improvement; retain all terminal leaves; stop gap <= epsilon.";
pub fn generate(epsilon: Q, dim: usize, length: &str, sample: &str) -> Value {
    let initial = if dim == 1 {
        vec![[q(-2, 1), q(2, 1)]]
    } else {
        vec![[q(-1, 1), q(1, 1)], [q(1, 1), q(2, 1)]]
    };
    let b = to_bernstein(&initial);
    let mut queue = BinaryHeap::new();
    let mut inc = None;
    insert(&mut queue, 0, initial, b, &mut inc, sample);
    let mut next_id = 1;
    let mut history = vec![];
    while &inc.as_ref().unwrap().0 - &queue.peek().unwrap().lower > epsilon {
        let leaf = queue.pop().unwrap();
        let axis = if dim == 1 {
            0
        } else {
            let aw = (&leaf.bounds[0][1] - &leaf.bounds[0][0])
                / q(if length == "normalized" { 2 } else { 1 }, 1);
            let qw = &leaf.bounds[1][1] - &leaf.bounds[1][0];
            usize::from(aw < qw)
        };
        let mid = (&leaf.bounds[axis][0] + &leaf.bounds[axis][1]) / q(2, 1);
        let mut left = leaf.bounds.clone();
        let mut right = leaf.bounds.clone();
        left[axis][1] = mid.clone();
        right[axis][0] = mid;
        let (bl, br) = if dim == 1 {
            (to_bernstein(&left), to_bernstein(&right))
        } else {
            split_tensor(&leaf.b, axis)
        };
        let mut h = json!({"parent":leaf.id,"children":[next_id,next_id+1]});
        if dim == 2 {
            h["axis"] = json!(axis);
        }
        history.push(h);
        insert(&mut queue, next_id, left, bl, &mut inc, sample);
        insert(&mut queue, next_id + 1, right, br, &mut inc, sample);
        next_id += 2;
    }
    let lower = queue.peek().unwrap().lower.clone();
    let (upper, candidate) = inc.unwrap();
    let aq = if dim == 1 {
        vec![&candidate[0] / q(2, 1), q(2, 1)]
    } else {
        candidate
    };
    let y = &aq[0] * &aq[1];
    let mut leaves = queue.into_vec();
    if dim == 1 {
        leaves.sort_by(|a, b| a.bounds.cmp(&b.bounds));
    } else {
        leaves.sort_by_key(|l| l.id);
    }
    let leaves: Vec<_> = leaves
        .into_iter()
        .map(|l| {
            let mut v = json!({"id":l.id,"lower":js(&l.lower)});
            if dim == 1 {
                v["interval"] = json!(l.bounds[0].iter().map(text).collect::<Vec<_>>());
                v["coefficients"] = json!(l.b.iter().map(text).collect::<Vec<_>>());
            } else {
                v["box"] = json!(l
                    .bounds
                    .iter()
                    .map(|p| p.iter().map(text).collect::<Vec<_>>())
                    .collect::<Vec<_>>());
                v["coefficients"] = json!(l
                    .b
                    .chunks(5)
                    .map(|p| p.iter().map(text).collect::<Vec<_>>())
                    .collect::<Vec<_>>());
            }
            v
        })
        .collect();
    let mut bound = json!({"method":if dim==1{"normalized Bernstein"}else{"original tensor Bernstein reconstruction"},"epsilon":js(&epsilon),"evaluations":next_id,"terminal_regions":leaves.len(),"candidate_y":js(&y),"candidate_aq":aq.iter().map(text).collect::<Vec<_>>(),"lower":js(&lower),"upper":js(&upper),"gap":js(&(&upper-&lower)),"history":history,"leaves":leaves,"rule":if dim==1{RED_RULE}else{TENSOR_RULE}});
    if dim == 2 {
        bound["length_rule"] = json!(length);
        bound["sample_rule"] = json!(sample);
    }
    bound
}
fn inverse(b: &[Q]) -> Vec<Q> {
    let mut out = vec![Q::zero(); 5];
    for i in 0..5 {
        for j in 0..5 - i {
            out[i + j] += &b[i]
                * q(
                    comb(4, i) * comb(4 - i, j) * if j % 2 == 0 { 1 } else { -1 },
                    1,
                );
        }
    }
    out
}
fn multiply(a: &[Q], b: &[Q]) -> Vec<Q> {
    let mut p = vec![Q::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            p[i + j] += x * y;
        }
    }
    p
}
fn pow(a: &[Q], n: usize) -> Vec<Q> {
    let mut p = vec![Q::one()];
    for _ in 0..n {
        p = multiply(&p, a);
    }
    p
}
/// Independent polynomial composition by multiplication, without conversion/binomials.
fn independent_power(bounds: &[[Q; 2]]) -> Vec<Q> {
    let mut p = vec![Q::zero(); if bounds.len() == 1 { 5 } else { 25 }];
    for (n, c) in [(0, q(1, 1)), (1, q(1, 10)), (2, q(-2, 1)), (4, q(1, 1))] {
        let a = pow(&[bounds[0][0].clone(), &bounds[0][1] - &bounds[0][0]], n);
        if bounds.len() == 1 {
            for i in 0..=n {
                p[i] += &c * &a[i];
            }
        } else {
            let b = pow(&[bounds[1][0].clone(), &bounds[1][1] - &bounds[1][0]], n);
            for i in 0..=n {
                for j in 0..=n {
                    p[i * 5 + j] += &c * &a[i] * &b[j];
                }
            }
        }
    }
    p
}
pub fn verify_bound(c: &Value) -> Result<Value> {
    fn check(ok: bool, msg: &str) -> Result<()> {
        if ok {
            Ok(())
        } else {
            Err(msg.into())
        }
    }
    let dim = if c["method"] == "normalized Bernstein" {
        1
    } else {
        2
    };
    let initial = if dim == 1 {
        vec![[q(-2, 1), q(2, 1)]]
    } else {
        vec![[q(-1, 1), q(1, 1)], [q(1, 1), q(2, 1)]]
    };
    let mut live = BTreeMap::from([(0u64, initial)]);
    let mut used = BTreeSet::from([0u64]);
    let history = c["history"].as_array().ok_or("missing history")?;
    for h in history {
        let parent = h["parent"].as_u64().ok_or("bad parent")?;
        let bounds = live
            .remove(&parent)
            .ok_or("parent absent or already split")?;
        let axis = h.get("axis").and_then(Value::as_u64).unwrap_or(0) as usize;
        check(axis < dim, "bad axis")?;
        let children = h["children"].as_array().ok_or("bad children")?;
        check(children.len() == 2, "not binary")?;
        let mid = (&bounds[axis][0] + &bounds[axis][1]) / q(2, 1);
        for (i, ch) in children.iter().enumerate() {
            let id = ch.as_u64().ok_or("bad child")?;
            check(used.insert(id), "repeated child")?;
            let mut b = bounds.clone();
            b[axis][1 - i] = mid.clone();
            live.insert(id, b);
        }
    }
    let leaves = c["leaves"].as_array().ok_or("missing leaves")?;
    check(
        leaves.len() == live.len()
            && leaves.len() as u64 == c["terminal_regions"].as_u64().unwrap(),
        "leaf count",
    )?;
    check(
        c["evaluations"].as_u64() == Some(used.len() as u64) && used.len() == 1 + 2 * history.len(),
        "evaluation count",
    )?;
    let mut lowers = vec![];
    let mut intervals = vec![];
    for l in leaves {
        let id = l["id"].as_u64().ok_or("bad leaf id")?;
        let bounds = live.remove(&id).ok_or("duplicate/missing leaf")?;
        if dim == 1 {
            intervals.push(bounds[0].clone());
        }
        let spans = if dim == 1 {
            vec![l["interval"].clone()]
        } else {
            l["box"].as_array().unwrap().clone()
        };
        check(spans.len() == dim, "box dimension")?;
        for (j, s) in spans.iter().enumerate() {
            check(
                s.as_array().is_some_and(|s| s.len() == 2) && [qs(&s[0]), qs(&s[1])] == bounds[j],
                "box mismatch",
            )?;
        }
        let b: Vec<Q> = if dim == 1 {
            l["coefficients"]
                .as_array()
                .unwrap()
                .iter()
                .map(qs)
                .collect()
        } else {
            l["coefficients"]
                .as_array()
                .unwrap()
                .iter()
                .flat_map(|r| r.as_array().unwrap().iter().map(qs))
                .collect()
        };
        check(
            b.len() == if dim == 1 { 5 } else { 25 },
            "coefficient count",
        )?;
        let recovered = if dim == 1 {
            inverse(&b)
        } else {
            let a: Vec<Q> = b.chunks(5).flat_map(inverse).collect();
            let mut result = vec![Q::zero(); 25];
            for j in 0..5 {
                let col = inverse(&(0..5).map(|i| a[i * 5 + j].clone()).collect::<Vec<_>>());
                for i in 0..5 {
                    result[i * 5 + j] = col[i].clone();
                }
            }
            result
        };
        check(
            recovered == independent_power(&bounds),
            "polynomial coefficient mismatch",
        )?;
        let lower = qs(&l["lower"]);
        check(Some(&lower) == b.iter().min(), "leaf lower mismatch")?;
        lowers.push(lower);
    }
    if dim == 1 {
        intervals.sort();
        check(
            intervals.first().is_some_and(|s| s[0] == q(-2, 1))
                && intervals.last().is_some_and(|s| s[1] == q(2, 1))
                && intervals.windows(2).all(|p| p[0][1] == p[1][0]),
            "interval adjacency",
        )?;
    }
    let lower = qs(&c["lower"]);
    let upper = qs(&c["upper"]);
    let gap = qs(&c["gap"]);
    check(Some(&lower) == lowers.iter().min(), "global lower mismatch")?;
    let a = qs(&c["candidate_aq"][0]);
    let b = qs(&c["candidate_aq"][1]);
    check(
        a >= q(-1, 1) && a <= q(1, 1) && b >= q(1, 1) && b <= q(2, 1),
        "infeasible candidate",
    )?;
    check(
        qs(&c["candidate_y"]) == &a * &b && upper == phi(&(&a * &b)),
        "candidate or upper mismatch",
    )?;
    check(
        gap >= Q::zero() && gap == upper - lower && gap <= qs(&c["epsilon"]),
        "gap mismatch",
    )?;
    Ok(
        json!({"passed":true,"coverage":"exact binary tree (plus sorted interval check in 1D)","all_leaf_coefficients":"independent Bernstein-basis expansion equals direct polynomial composition","candidate_lift_feasibility":true,"upper_bound_evaluation":true,"global_lower_and_gap":true}),
    )
}
pub fn algebra() -> Value {
    let r = q(2073, 2048);
    let g = q(4, 1) * &r * (&r * &r - Q::one()) - q(1, 10);
    let lower = parse("-103715923169/1030792151040");
    let upper = phi(&(-&r));
    let al = &upper - &g * &g / q(4, 1);
    let lhs = vec![Q::one() - &al, q(-1, 10), q(-2, 1), Q::zero(), Q::one()];
    let square = pow(&[-&r + &g / q(2, 1), Q::one()], 2);
    let mut factor = pow(&[r.clone(), Q::one()], 2);
    factor[0] += q(2, 1) * &r * &r - q(3, 1);
    let mut rhs = multiply(&pow(&[-&r, Q::one()], 2), &factor);
    for i in 0..square.len() {
        rhs[i] += &square[i];
    }
    assert_eq!(lhs, rhs);
    let average = (phi(&q(-1, 10)) + phi(&q(1, 10))) / q(2, 1);
    json!({"equation_26_identity":"phi(-x) - (phi(-r) - g^2/4) equals the stated sum of squares and product","coefficient_identity_verified":true,"r":js(&r),"g":js(&g),"lhs_power_coefficients":lhs.iter().map(text).collect::<Vec<_>>(),"rhs_power_coefficients":rhs.iter().map(text).collect::<Vec<_>>(),"minimum_factor_for_x_nonnegative":js(&(q(3,1)*&r*&r-q(3,1))),"algebraic_global_lower":js(&al),"algebraic_lower_minus_paper_lower":js(&(&al-&lower)),"paper_lower":js(&lower),"paper_upper":js(&upper),"paper_gap":js(&(&upper-&lower)),"gap_strictly_less_than_1e_minus_6":upper-lower<q(1,1000000),"nonconvexity_average":js(&average),"pareto_front":"For y in [-1,1], (y-1)^2 decreases strictly and (y+1)^2 increases strictly; outside, the nearest endpoint dominates. Every y in [-2,2] lifts to (y/2,2) in K."})
}
pub fn reproduce(out: &Path, all: bool) -> Result<Value> {
    let mut normalized = vec![];
    let mut tensor = vec![];
    let variants = if all {
        vec![
            ("normalized", "corners-center"),
            ("normalized", "nine-grid"),
            ("physical", "corners-center"),
            ("physical", "nine-grid"),
        ]
    } else {
        vec![("normalized", "corners-center")]
    };
    for dim in [1, 2] {
        for &(length, sample) in if dim == 1 { &variants[..1] } else { &variants } {
            for exponent in [2u32, 4, 6] {
                let start = std::time::Instant::now();
                let mut bound = generate(q(1, 10i64.pow(exponent)), dim, length, sample);
                bound["verification"] = verify_bound(&bound)?;
                let name = if dim == 1 {
                    format!("bound_normalized_1e-{exponent}.json")
                } else {
                    format!("bound_tensor_{length}_{sample}_1e-{exponent}.json")
                };
                atomic_json(&out.join(name), &bound)?;
                println!(
                    "{} {} {} 1e-{} evaluations={} leaves={} verified {:.3}s",
                    dim,
                    length,
                    sample,
                    exponent,
                    bound["evaluations"],
                    bound["terminal_regions"],
                    start.elapsed().as_secs_f64()
                );
                bound.as_object_mut().unwrap().remove("leaves");
                bound.as_object_mut().unwrap().remove("history");
                if dim == 1 {
                    normalized.push(bound)
                } else {
                    tensor.push(bound)
                }
            }
        }
    }
    let exact = normalized[2]["candidate_y"] == "-2073/2048"
        && normalized[2]["lower"] == "-103715923169/1030792151040"
        && normalized[2]["upper"] == "-8850396451483/87960930222080";
    let summary = json!({"normalized":normalized,"two_dimensional":tensor,"algebra":algebra(),"stationary_root_row":"unverified: supplied brackets and deterministic refinement/counting protocol not present in manuscript","paper_equation_25_exact_match":exact});
    atomic_json(&out.join("results.json"), &summary)?;
    Ok(summary)
}
