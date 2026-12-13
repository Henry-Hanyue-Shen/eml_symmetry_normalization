import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace EMLExt
open Complex

def root (z : ℂ) : ℂ := z ^ ((2 : ℂ)⁻¹)
def plusRoot (z : ℂ) : ℂ := I*z + root (1-z^2)
def minusRoot (z : ℂ) : ℂ := -I*z + root (1-z^2)
/-- The logarithmic principal formula, with the principal square root.
    Boundary values are fixed by mathlib's principal Log and power. -/
def acosC (z : ℂ) : ℂ := (Real.pi : ℂ)/2 + I*log (plusRoot z)

theorem root_sq (z : ℂ) : root z ^ 2 = z := by
  exact cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)

theorem root_product (z : ℂ) : plusRoot z * minusRoot z = 1 := by
  calc
    _ = root (1-z^2)^2 + z^2 := by
      unfold plusRoot minusRoot
      ring_nf
      rw [I_sq]
      ring
    _ = 1 := by rw [root_sq]; ring

theorem plusRoot_ne_zero (z : ℂ) : plusRoot z ≠ 0 := by
  intro h
  have hp := root_product z
  rw [h, zero_mul] at hp
  exact zero_ne_one hp

theorem minusRoot_eq_inv (z : ℂ) : minusRoot z = (plusRoot z)⁻¹ := by
  have h := root_product z
  have hn := plusRoot_ne_zero z
  calc
    _ = (plusRoot z)⁻¹ * (plusRoot z * minusRoot z) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    _ = _ := by rw [h, mul_one]

theorem root_norm_le (z : ℂ) : ‖root (1-z^2)‖ ≤ ‖z‖+1 := by
  have hs : ‖root (1-z^2)‖^2 = ‖1-z^2‖ := by
    rw [← norm_pow, root_sq]
  have ht : ‖1-z^2‖ ≤ 1+‖z‖^2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖+‖z^2‖ := norm_sub_le _ _
      _ = _ := by rw [norm_one, norm_pow]
  nlinarith [norm_nonneg z, norm_nonneg (root (1-z^2))]

theorem plusRoot_norm_le (z : ℂ) : ‖plusRoot z‖ ≤ 2*‖z‖+1 := by
  have h := norm_add_le (I*z) (root (1-z^2))
  simp only [norm_mul, norm_I, one_mul] at h
  exact h.trans (by linarith [root_norm_le z])

theorem minusRoot_norm_le (z : ℂ) : ‖minusRoot z‖ ≤ 2*‖z‖+1 := by
  have h := norm_add_le (-I*z) (root (1-z^2))
  simp only [norm_mul, norm_neg, norm_I, one_mul] at h
  exact h.trans (by linarith [root_norm_le z])

theorem log_norm_le (z : ℂ) (hz : z ≠ 0) :
    ‖log z‖ ≤ ‖z‖ + ‖z⁻¹‖ + Real.pi := by
  have hu := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hz)
  have hl := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (inv_ne_zero hz))
  rw [norm_inv, Real.log_inv] at hl
  have hab : |Real.log ‖z‖| ≤ ‖z‖+‖z⁻¹‖ := by
    rw [norm_inv]
    exact abs_le.mpr ⟨by linarith [norm_nonneg z],
      by linarith [inv_nonneg.mpr (norm_nonneg z)]⟩
  have ha : |arg z| ≤ Real.pi :=
    abs_le.mpr ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩
  have hn := abs_le_abs_re_add_abs_im (log z)
  rw [log_re, log_im] at hn
  simpa only [← norm_eq_abs] using hn.trans (add_le_add hab ha)

theorem acosC_norm_le (z : ℂ) :
    ‖acosC z‖ ≤ 4*‖z‖+2+2*Real.pi := by
  have h := norm_add_le ((Real.pi : ℂ)/2) (I*log (plusRoot z))
  simp only [norm_div, norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_mul, norm_I, one_mul] at h
  have hl := log_norm_le (plusRoot z) (plusRoot_ne_zero z)
  rw [← minusRoot_eq_inv] at hl
  have hp := plusRoot_norm_le z
  have hm := minusRoot_norm_le z
  change ‖(Real.pi : ℂ)/2 + I*log (plusRoot z)‖ ≤ _
  linarith [Real.pi_pos]

theorem exp_norm_le (z : ℂ) : ‖exp z‖ ≤ Real.exp ‖z‖ := by
  rw [norm_eq_abs, abs_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self z.re).trans (abs_re_le_abs z))

theorem cos_norm_le (z : ℂ) : ‖cos z‖ ≤ Real.exp ‖z‖ := by
  have h := norm_add_le (exp (z*I)) (exp (-z*I))
  have hp := exp_norm_le (z*I)
  have hm := exp_norm_le (-z*I)
  simp only [norm_mul, norm_I, mul_one, norm_neg] at hp hm
  change ‖(exp (z*I)+exp (-z*I))/2‖ ≤ _
  rw [norm_div]
  norm_num only [norm_ofNat]
  linarith

theorem acosC_exponential (z : ℂ) :
    exp (acosC z * I) = z + I*root (1-z^2) := by
  have hp : exp ((Real.pi : ℂ)/2*I) = I := by
    rw [exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have he : acosC z * I = (Real.pi : ℂ)/2*I - log (plusRoot z) := by
    unfold acosC
    calc
      _ = (Real.pi : ℂ)/2*I + I^2*log (plusRoot z) := by ring
      _ = _ := by rw [I_sq]; ring
  rw [he, sub_eq_add_neg, exp_add, hp, exp_neg, exp_log (plusRoot_ne_zero z),
    ← minusRoot_eq_inv]
  unfold minusRoot
  calc
    _ = -I^2*z+I*root (1-z^2) := by ring
    _ = _ := by rw [I_sq]; ring

theorem cos_acosC (z : ℂ) : cos (acosC z) = z := by
  apply cos_eq_iff_quadratic.mpr
  rw [acosC_exponential]
  calc
    _ = I^2*root (1-z^2)^2-z^2+1 := by ring
    _ = 0 := by rw [I_sq, root_sq]; ring

end EMLExt
