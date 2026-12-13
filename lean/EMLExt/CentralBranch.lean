import EMLExt.Recovery
import InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace EMLExt

def centralFeature (k : ℕ) (x : ℝ) : ℝ := Real.cos ((4*k)*Real.arcsin x)
def centralRecover (k : ℕ) (y : ℝ) : ℝ :=
  Real.sin (Real.arccos y/(4*k))

/-- For frequencies divisible by four, the centered phase formula is an
exact evaluation of the original cos/acos feature on its whole domain. -/
theorem centralFeature_eq (k : ℕ) (x : ℝ) :
    centralFeature k x = feature (4*k) x := by
  unfold centralFeature feature
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have he : (4*(k : ℝ))*(Real.pi/2-Real.arcsin x) =
      (k : ℝ)*(2*Real.pi)-(4*k)*Real.arcsin x := by ring
  rw [he, Real.cos_nat_mul_two_pi_sub]

theorem centralRecover_range (k : ℕ) (y : ℝ) : inUnit (centralRecover k y) :=
  ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

theorem central_recover {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : inUnit y) :
    feature (4*k) (centralRecover k y) = y := by
  rw [← centralFeature_eq]
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hge : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hlo : -(Real.pi/2) ≤ Real.arccos y/(4*k) := by
    have hp : 0 ≤ Real.arccos y/(4*k) := div_nonneg (Real.arccos_nonneg _) (by positivity)
    linarith [Real.pi_pos]
  have hhi : Real.arccos y/(4*k) ≤ Real.pi/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(k : ℝ))).mpr
    nlinarith [Real.arccos_le_pi y, Real.pi_pos]
  unfold centralFeature centralRecover
  rw [Real.arcsin_sin hlo hhi]
  have he : (4*(k : ℝ))*(Real.arccos y/(4*k)) = Real.arccos y := by field_simp
  rw [he, Real.cos_arccos hy.1 hy.2]

theorem feature_derivative {ν x : ℝ} (hx : -1 < x) (hx1 : x < 1) :
    HasDerivAt (feature ν)
      (ν*Real.sin (ν*Real.arccos x)/Real.sqrt (1-x^2)) x := by
  have hi := (Real.hasDerivAt_arccos (x := x) (by linarith) (by linarith)).const_mul ν
  convert (Real.hasDerivAt_cos (ν*Real.arccos x)).comp x hi using 1 <;>
    simp [feature, Function.comp_def] <;> ring

theorem feature_derivative_bound {ν x : ℝ} (hν : 0 ≤ ν)
    (hx : -1/2 ≤ x) (hx1 : x ≤ 1/2) :
    |ν*Real.sin (ν*Real.arccos x)/Real.sqrt (1-x^2)| ≤ 2*ν := by
  have hsq : 0 ≤ 1-x^2 := by nlinarith
  have hs := Real.sq_sqrt hsq
  have hsn := Real.sqrt_nonneg (1-x^2)
  have hsp : 0 < Real.sqrt (1-x^2) := by nlinarith
  have hslo : 1/2 ≤ Real.sqrt (1-x^2) := by nlinarith
  rw [abs_div, abs_mul, abs_of_nonneg hν, abs_of_pos hsp]
  apply (div_le_iff₀ hsp).mpr
  have hu := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (ν*Real.arccos x)) hν
  have hm := mul_nonneg hν (sub_nonneg.mpr hslo)
  nlinarith

/-- On the central input interval, rounding sensitivity is linear in
frequency. No machine rounding behavior is assumed in this theorem. -/
theorem feature_rounding {ν x y : ℝ} (hν : 0 ≤ ν)
    (hx : x ∈ Set.Icc (-1/2 : ℝ) (1/2))
    (hy : y ∈ Set.Icc (-1/2 : ℝ) (1/2)) :
    |feature ν y-feature ν x| ≤ 2*ν*|y-x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := feature ν)
    (f' := fun t => ν*Real.sin (ν*Real.arccos t)/Real.sqrt (1-t^2))
    (C := 2*ν) (s := Set.Icc (-1/2 : ℝ) (1/2))
    (fun t ht => (feature_derivative (ν := ν) (by linarith [ht.1])
      (by linarith [ht.2])).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using
      feature_derivative_bound hν ht.1 ht.2)
    (convex_Icc _ _) hx hy
  simpa only [Real.norm_eq_abs] using h

end EMLExt
