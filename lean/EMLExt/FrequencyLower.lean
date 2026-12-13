import EMLExt.FrequencyGeometry

noncomputable section
namespace EMLExt

/-- An integer discriminant supplies a global lower bound without
enumerating the stationary points of the oscillatory loss. -/
theorem frequency_product_lower (t : ℝ) :
    1 ≤ 45 * fit (Real.sqrt 2) t * (4*|t|+3)^2 := by
  obtain ⟨n, hn, hqn⟩ := nearest_odd t
  obtain ⟨m, hm, hpm⟩ := nearest_odd (Real.sqrt 2*t)
  let p : ℝ := 2*(m : ℝ)+1
  let q : ℝ := 2*(n : ℝ)+1
  let s : ℝ := Real.sqrt 2
  let A : ℝ := |Real.cos (s*t)|
  let B : ℝ := |Real.cos t|
  let C : ℝ := 4*|t|+3
  have hs : 0 ≤ s := Real.sqrt_nonneg 2
  have hs2 : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hsu : s ≤ 2 := by nlinarith
  have hd : 1 ≤ |p^2-2*q^2| := by
    dsimp [p,q]
    exact_mod_cast odd_discriminant m n
  have hq : |q| ≤ |t|+1 := hqn
  have hp : |p| ≤ 2*|t|+1 := by
    change |p| ≤ |s*t|+1 at hpm
    rw [abs_mul, abs_of_nonneg hs] at hpm
    have hu := mul_le_mul_of_nonneg_right hsu (abs_nonneg t)
    linarith
  have hdiff : |p-s*q| ≤ 3*A+6*B := by
    have hid : p-s*q = -(2*(s*t)/Real.pi-p)+s*(2*t/Real.pi-q) := by ring
    rw [hid]
    have htri := abs_add (-(2*(s*t)/Real.pi-p)) (s*(2*t/Real.pi-q))
    rw [abs_neg, abs_mul, abs_of_nonneg hs] at htri
    have hb := mul_le_mul_of_nonneg_left hn hs
    have hu := mul_le_mul_of_nonneg_right hsu (show 0 ≤ 3*B by positivity)
    change |2*(s*t)/Real.pi-p| ≤ 3*A at hm
    change s*|2*t/Real.pi-q| ≤ s*(3*B) at hb
    nlinarith
  have hsum : |p+s*q| ≤ C := by
    have htri := abs_add p (s*q)
    rw [abs_mul, abs_of_nonneg hs] at htri
    have hb := mul_le_mul_of_nonneg_left hq hs
    have hu := mul_le_mul_of_nonneg_right hsu (show 0 ≤ |t|+1 by positivity)
    dsimp [C]
    nlinarith
  have hfactor : p^2-2*q^2 = (p-s*q)*(p+s*q) := by
    calc
      _ = p^2-s^2*q^2 := by rw [hs2]
      _ = _ := by ring
  rw [hfactor, abs_mul] at hd
  have hmul := mul_le_mul hdiff hsum (abs_nonneg (p+s*q)) (show 0 ≤ 3*A+6*B by positivity)
  have hbc : 1 ≤ (3*A+6*B)*C := hd.trans hmul
  have hsquare : 1 ≤ (3*A+6*B)^2*C^2 := by
    nlinarith only [hbc,sq_nonneg ((3*A+6*B)*C-1)]
  have hab : (3*A+6*B)^2 ≤ 45*fit s t := by
    have hA : A^2 = (Real.cos (s*t))^2 := sq_abs _
    have hB : B^2 = (Real.cos t)^2 := sq_abs _
    dsimp [fit]
    nlinarith only [hA,hB,sq_nonneg (2*A-B)]
  have hfinal := mul_le_mul_of_nonneg_right hab (sq_nonneg C)
  exact hsquare.trans hfinal

theorem frequency_window_lower {T t : ℝ} (hT : 0 ≤ T) (ht : |t| ≤ T) :
    1/(45*(4*T+3)^2) ≤ fit (Real.sqrt 2) t := by
  have hc : 0 < 45*(4*T+3)^2 := by positivity
  apply (div_le_iff₀ hc).mpr
  have h := frequency_product_lower t
  have hs : (4*|t|+3)^2 ≤ (4*T+3)^2 := by nlinarith [abs_nonneg t]
  have hf := fit_nonneg (Real.sqrt 2) t
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 45*fit (Real.sqrt 2) t by positivity)
  nlinarith

theorem frequency_fit_positive (t : ℝ) : 0 < fit (Real.sqrt 2) t := by
  have h := frequency_window_lower (abs_nonneg t) (le_refl |t|)
  have hp : 0 < 1/(45*(4*|t|+3)^2) := by positivity
  exact hp.trans_le h

end EMLExt
