//! Source-level, path-sensitive operation accounting. See BUDGET_ACCOUNTING.md.
use serde::{Deserialize, Serialize};
use std::{cell::Cell, cmp::Ordering};

#[derive(Clone, Copy, Debug)]
pub enum Category {
    Model,
    Objectives,
    Decode,
    Variation,
    SelectionSurvival,
    Other,
}
use Category::*;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counts {
    pub flops: u64,
    pub elem_calls: u64,
    pub fp_compares: u64,
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Categories {
    pub model: Counts,
    pub objectives: Counts,
    pub decode: Counts,
    pub variation: Counts,
    pub selection_survival: Counts,
    pub other: Counts,
}
impl Categories {
    pub fn values(&self) -> [Counts; 6] {
        [
            self.model,
            self.objectives,
            self.decode,
            self.variation,
            self.selection_survival,
            self.other,
        ]
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct Budget {
    pub eml_calls: u64,
    pub flops: u64,
    pub elem_calls: u64,
    pub fp_compares: u64,
    pub by_category: Categories,
}
struct State {
    active: Cell<bool>,
    category: Cell<Category>,
    counts: [Cell<Counts>; 6],
    eml: Cell<u64>,
}
thread_local! {
    static STATE: State = const { State {
        active: Cell::new(false), category: Cell::new(Other),
        counts: [const { Cell::new(Counts { flops: 0, elem_calls: 0, fp_compares: 0 }) }; 6],
        eml: Cell::new(0),
    }};
}
pub struct Session;
impl Session {
    pub fn start() -> Self {
        STATE.with(|s| {
            assert!(!s.active.replace(true), "nested budget session");
            s.category.set(Other);
            s.eml.set(0);
            for c in &s.counts {
                c.set(Counts::default());
            }
        });
        Self
    }
}
impl Drop for Session {
    fn drop(&mut self) {
        STATE.with(|s| s.active.set(false));
    }
}
pub struct Scope(Category);
pub fn scope(category: Category) -> Scope {
    Scope(STATE.with(|s| s.category.replace(category)))
}
impl Drop for Scope {
    fn drop(&mut self) {
        STATE.with(|s| s.category.set(self.0));
    }
}
pub fn uncounted<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            STATE.with(|s| s.active.set(self.0));
        }
    }
    let _restore = Restore(STATE.with(|s| s.active.replace(false)));
    f()
}
#[inline]
pub fn add(arithmetic: u64, elementary: u64, comparisons: u64) {
    STATE.with(|s| {
        if s.active.get() {
            let cell = &s.counts[s.category.get() as usize];
            let mut c = cell.get();
            c.flops += arithmetic + elementary;
            c.elem_calls += elementary;
            c.fp_compares += comparisons;
            cell.set(c);
        }
    });
}
#[inline]
pub fn atom() {
    STATE.with(|s| {
        if s.active.get() {
            s.eml.set(s.eml.get() + 1);
        }
    });
}
pub fn snapshot() -> Budget {
    STATE.with(|s| {
        let [model, objectives, decode, variation, selection_survival, other] =
            s.counts.each_ref().map(Cell::get);
        let by_category = Categories {
            model,
            objectives,
            decode,
            variation,
            selection_survival,
            other,
        };
        let mut b = Budget {
            eml_calls: s.eml.get(),
            by_category,
            ..Budget::default()
        };
        for c in by_category.values() {
            b.flops += c.flops;
            b.elem_calls += c.elem_calls;
            b.fp_compares += c.fp_compares;
        }
        b
    })
}
macro_rules! compare {
    ($name:ident, $op:tt) => { #[inline] pub fn $name(a: f64, b: f64) -> bool { add(0, 0, 1); a $op b } };
}
compare!(lt, <);
compare!(le, <=);
compare!(gt, >);
compare!(eq, ==);
// Bit classification uses integer operations.
#[inline]
pub fn is_nan(v: f64) -> bool {
    v.to_bits() & 0x7fff_ffff_ffff_ffff > 0x7ff0_0000_0000_0000
}
#[inline]
pub fn is_finite(v: f64) -> bool {
    v.to_bits() & 0x7ff0_0000_0000_0000 != 0x7ff0_0000_0000_0000
}
#[inline]
pub fn min(a: f64, b: f64) -> f64 {
    add(0, 0, 1);
    a.min(b)
}
#[inline]
pub fn max(a: f64, b: f64) -> f64 {
    add(0, 0, 1);
    a.max(b)
}
#[inline]
pub fn cmp(a: f64, b: f64) -> Ordering {
    add(0, 0, 1);
    a.total_cmp(&b)
}
#[inline]
pub fn clamp(a: f64, lo: f64, hi: f64) -> f64 {
    assert!(le(lo, hi));
    if lt(a, lo) {
        lo
    } else if gt(a, hi) {
        hi
    } else {
        a
    }
}
/// rand 0.9 StandardUniform<f64>: one multiply; integer RNG/conversion costs zero.
#[inline]
pub fn random(rng: &mut impl rand::Rng) -> f64 {
    add(1, 0, 0);
    rng.random()
}
/// rand 0.9 sample_single, valid finite bounds: width, mantissa shift, scale, translate.
#[inline]
pub fn random_range(rng: &mut impl rand::Rng, b: f64) -> f64 {
    add(4, 0, 2); // Range::is_empty and sample_single's low <= high check.
    rng.random_range(-b..b)
}
/// All callers use literal p=0.5; Bernoulli's probability setup is constant folded.
#[inline]
pub fn coin(rng: &mut impl rand::Rng) -> bool {
    rng.random_bool(0.5)
}

pub fn thread_cpu_seconds() -> crate::run::Result<f64> {
    let mut t = std::mem::MaybeUninit::<libc::timespec>::uninit();
    // The run stays on this Rayon worker; never use process-wide CPU time.
    if unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, t.as_mut_ptr()) } != 0 {
        return Err(std::io::Error::last_os_error().into());
    }
    let t = unsafe { t.assume_init() };
    Ok(t.tv_sec as f64 + t.tv_nsec as f64 * 1e-9)
}
