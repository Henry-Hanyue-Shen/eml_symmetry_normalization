import EMLExt.CentralBranch

noncomputable section
namespace EMLExt
open Finset

def phase : ℝ := 2418859/1000000
def partialExp (n : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range n, z^j/(j.factorial : ℂ)
def partialCos (n : ℕ) (x : ℝ) : ℝ := (partialExp n ((x : ℂ)*Complex.I)).re

/-- Classical exponential-series remainder; the proof pattern also appears
in the archived NonpolyControl analysis, whose unfinished audit is not used. -/
theorem partial_cos_remainder {n : ℕ} {x r : ℝ}
    (hx : |x| ≤ r) (hr : r/(n+1) ≤ 1/2) :
    |Real.cos x-partialCos n x| ≤ 2*r^n/(n.factorial : ℝ) := by
  have hz : Complex.abs ((x : ℂ)*Complex.I) ≤ r := by simpa using hx
  have hh : Complex.abs ((x : ℂ)*Complex.I)/(n+1) ≤ 1/2 :=
    (div_le_div_of_nonneg_right hz (by positivity)).trans hr
  have he := Complex.exp_bound' (n := n) (x := (x : ℂ)*Complex.I) (by simpa using hh)
  have hp := Complex.abs_re_le_abs
    (Complex.exp ((x : ℂ)*Complex.I)-partialExp n ((x : ℂ)*Complex.I))
  have hrp := pow_le_pow_left₀ (Complex.abs.nonneg ((x : ℂ)*Complex.I)) hz n
  have hfrac : Complex.abs ((x : ℂ)*Complex.I)^n/(n.factorial : ℝ)*2 ≤
      2*r^n/(n.factorial : ℝ) := by
    have ht := div_le_div_of_nonneg_right hrp (by positivity : 0 ≤ (n.factorial : ℝ))
    calc
      _ ≤ (r^n/(n.factorial : ℝ))*2 := mul_le_mul_of_nonneg_right ht (by norm_num)
      _ = _ := by ring
  have heq : (Complex.exp ((x : ℂ)*Complex.I)-partialExp n ((x : ℂ)*Complex.I)).re =
      Real.cos x-partialCos n x := by simp [partialCos, Complex.exp_re]
  rw [heq] at hp
  exact hp.trans (he.trans hfrac)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem phase_partial_bound : |partialCos 24 phase+3/4| ≤ 1/2000000 := by
  norm_num [partialCos, partialExp, phase, Finset.sum_range_succ, pow_succ,
    Nat.factorial, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, abs_div]

theorem phase_cos_bound : |Real.cos phase+3/4| ≤ 1/1000000 := by
  have ht := partial_cos_remainder (n := 24) (x := phase) (r := 3)
    (by norm_num [phase, abs_div]) (by norm_num)
  have ha : |Real.cos phase+3/4| ≤
      |Real.cos phase-partialCos 24 phase|+|partialCos 24 phase+3/4| := by
    convert abs_add (Real.cos phase-partialCos 24 phase) (partialCos 24 phase+3/4) using 1 <;> ring
  have hp := phase_partial_bound
  norm_num [Nat.factorial] at ht
  linarith

end EMLExt
