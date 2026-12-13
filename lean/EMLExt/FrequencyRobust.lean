import EMLExt.FrequencyLower

noncomputable section
namespace EMLExt

theorem cosine_lipschitz (x y : ℝ) : |Real.cos y-Real.cos x| ≤ |y-x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cos) (f' := fun t => -Real.sin t) (C := 1) (s := Set.univ)
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (fun t _ => by simpa only [Real.norm_eq_abs,abs_neg] using Real.abs_sin_le_one t)
    convex_univ (x := x) (y := y) (by trivial) (by trivial)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem perturbed_fit_bound (α β t : ℝ) :
    fit α t ≤ 2*fit β t+2*(|α-β| * |t|)^2 := by
  let a := |Real.cos (α*t)|
  let b := |Real.cos (β*t)|
  let r := |α-β| * |t|
  have hr : 0 ≤ r := by positivity
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : a ≤ b+r := by
    have hl := cosine_lipschitz (β*t) (α*t)
    have hid : α*t-β*t = (α-β)*t := by ring
    rw [hid,abs_mul] at hl
    have ht := abs_add (Real.cos (α*t)-Real.cos (β*t)) (Real.cos (β*t))
    simp only [sub_add_cancel] at ht
    dsimp [a,b,r]
    linarith only [ht,hl]
  have hsq : a^2 ≤ 2*b^2+2*r^2 := by
    nlinarith only [ha,hb,hr,hc,sq_nonneg (b-r)]
  have ha2 : a^2 = (Real.cos (α*t))^2 := sq_abs _
  have hb2 : b^2 = (Real.cos (β*t))^2 := sq_abs _
  dsimp [r] at hsq
  dsimp [fit]
  nlinarith only [hsq,ha2,hb2,sq_nonneg (Real.cos t)]

/-- A finite input-accuracy condition preserving a positive global lower bound. -/
theorem frequency_robust_product {T β t : ℝ} (hT : 0 ≤ T) (ht : |t| ≤ T)
    (hβ : |β-Real.sqrt 2| * (T+1)*(4*T+3) ≤ 1/30) :
    1 ≤ 180*fit β t*(4*T+3)^2 := by
  let C := 4*T+3
  let r := |Real.sqrt 2-β| * |t|
  have hC : 0 < C := by dsimp [C]; positivity
  have hr : 0 ≤ r := by positivity
  have hdelta : |Real.sqrt 2-β| * (T+1)*C ≤ 1/30 := by
    simpa only [abs_sub_comm] using hβ
  have hsmall : r*C ≤ 1/30 := by
    have hm := mul_le_mul_of_nonneg_left (show |t| ≤ T+1 by linarith)
      (abs_nonneg (Real.sqrt 2-β))
    have hh := mul_le_mul_of_nonneg_right hm hC.le
    exact hh.trans hdelta
  have hsmall2 : r^2*C^2 ≤ 1/900 := by
    have hn := mul_nonneg hr hC.le
    have hh := mul_self_le_mul_self hn hsmall
    nlinarith only [hh]
  have hlo : 1 ≤ 45*fit (Real.sqrt 2) t*C^2 := by
    have hb := frequency_window_lower hT ht
    have hp : 0 < 45*C^2 := by positivity
    have hm := (div_le_iff₀ hp).mp hb
    nlinarith only [hm]
  have hfit := perturbed_fit_bound (Real.sqrt 2) β t
  change fit (Real.sqrt 2) t ≤ 2*fit β t+2*r^2 at hfit
  have hm := mul_le_mul_of_nonneg_right hfit (show 0 ≤ 45*C^2 by positivity)
  change 1 ≤ 180*fit β t*C^2
  ring_nf at hlo hm hsmall2 ⊢
  linarith only [hlo,hm,hsmall2]

theorem frequency_robust_lower {T β t : ℝ} (hT : 0 ≤ T) (ht : |t| ≤ T)
    (hβ : |β-Real.sqrt 2| ≤ 1/(30*(T+1)*(4*T+3))) :
    1/(180*(4*T+3)^2) ≤ fit β t := by
  have hp : 0 < 30*(T+1)*(4*T+3) := by positivity
  have hb := (le_div_iff₀ hp).mp hβ
  have hprod : |β-Real.sqrt 2| * (T+1)*(4*T+3) ≤ 1/30 := by nlinarith only [hb]
  have h := frequency_robust_product hT ht hprod
  apply (div_le_iff₀ (show 0 < 180*(4*T+3)^2 by positivity)).mpr
  nlinarith only [h]

end EMLExt
