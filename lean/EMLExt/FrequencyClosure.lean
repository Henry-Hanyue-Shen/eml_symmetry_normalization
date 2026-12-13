import EMLExt.FrequencyLower
import EMLExt.PellBounds

noncomputable section
namespace EMLExt

theorem actual_sample_fit_of_range {α : ℝ} (hα : 0 ≤ α) (hαπ : α ≤ Real.pi) (t : ℝ) :
    (feature t (Real.cos 1))^2+(feature t (Real.cos α))^2 = fit α t := by
  unfold feature fit
  rw [Real.arccos_cos (by norm_num) (by linarith [Real.two_le_pi]),
      Real.arccos_cos hα hαπ]
  ring

theorem window_minimum (α T : ℝ) (hT : 0 ≤ T) :
    ∃ t : ℝ, |t| ≤ T ∧ ∀ u : ℝ, |u| ≤ T → fit α t ≤ fit α u := by
  have hc : Continuous (fit α) := by
    exact (Real.continuous_cos.pow 2).add
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (-T) T).Nonempty from ⟨0,by constructor <;> linarith⟩)
    hc.continuousOn
  refine ⟨t,abs_le.mpr ht,?_⟩
  intro u hu
  exact hm (abs_le.mp hu)

theorem pell_window_lower (n : ℕ) {t : ℝ}
    (ht : |t| ≤ Real.pi*((pell n).2 : ℝ)/2) :
    1/(5445*((pell n).2 : ℝ)^2) ≤ fit (Real.sqrt 2) t := by
  let q : ℝ := (pell n).2
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (pell_facts n).1
  have hpi := mul_le_mul_of_nonneg_right Real.pi_le_four (by linarith : 0 ≤ q)
  have harg : 4*|t|+3 ≤ 11*q := by change |t| ≤ Real.pi*q/2 at ht; linarith
  have hs := mul_self_le_mul_self (show 0 ≤ 4*|t|+3 by positivity) harg
  have hf := fit_nonneg (Real.sqrt 2) t
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 45*fit (Real.sqrt 2) t by positivity)
  have hlo := frequency_product_lower t
  apply (div_le_iff₀ (show 0 < 5445*q^2 by positivity)).mpr
  nlinarith only [hh,hlo]

theorem pell_window_sandwich (n : ℕ) :
    let q : ℝ := (pell n).2
    ∃ t : ℝ, |t| ≤ Real.pi*q/2 ∧
      (∀ u : ℝ, |u| ≤ Real.pi*q/2 → fit (Real.sqrt 2) t ≤ fit (Real.sqrt 2) u) ∧
      1/(5445*q^2) ≤ fit (Real.sqrt 2) t ∧
      fit (Real.sqrt 2) t ≤ 1/q^2 := by
  dsimp only
  let q : ℝ := (pell n).2
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (pell_facts n).1
  have hT : 0 ≤ Real.pi*q/2 := by positivity
  obtain ⟨t,ht,hm⟩ := window_minimum (Real.sqrt 2) (Real.pi*q/2) hT
  refine ⟨t,ht,hm,pell_window_lower n ht,?_⟩
  have hc := (pell_loss_bound n).1
  have hu : fit (Real.sqrt 2) (Real.pi*q/2) ≤ 1/q^2 := by
    apply (le_div_iff₀ (show 0 < q^2 by positivity)).mpr
    nlinarith only [hc]
  exact (hm (Real.pi*q/2) (by rw [abs_of_nonneg hT])).trans hu

theorem frequency_arbitrarily_small {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ fit (Real.sqrt 2) t < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  let q : ℝ := (pell n).2
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (pell_facts n).1
  have hg : (n : ℝ)+1 ≤ q := by dsimp [q]; exact_mod_cast (pell_facts n).2.2.2.2.2
  have hnε := (div_lt_iff₀ hε).mp hn
  have hqε : 1 < ε*q := by nlinarith only [hnε,hg,hε]
  have hsq : q ≤ q^2 := by nlinarith only [hq]
  have hh := mul_le_mul_of_nonneg_left hsq hε.le
  have hc := (pell_loss_bound n).1
  change q^2*fit (Real.sqrt 2) (Real.pi*q/2) ≤ 1 at hc
  refine ⟨Real.pi*q/2,by positivity,?_⟩
  have hpos : 0 < q^2 := by positivity
  nlinarith only [hc,hqε,hh,hpos]

theorem no_unbounded_frequency_minimum :
    ¬∃ t : ℝ, ∀ u : ℝ, fit (Real.sqrt 2) t ≤ fit (Real.sqrt 2) u := by
  rintro ⟨t,ht⟩
  obtain ⟨u,_,hu⟩ := frequency_arbitrarily_small (frequency_fit_positive t)
  exact (not_lt_of_ge (ht u)) hu

theorem frequency_fit_even (α t : ℝ) : fit α (-t) = fit α t := by
  simp [fit,mul_neg,Real.cos_neg]

theorem frequency_midpoint_violation :
    (fit (Real.sqrt 2) (Real.pi/2)+fit (Real.sqrt 2) (-Real.pi/2))/2 <
      fit (Real.sqrt 2) 0 := by
  have h := (pell_loss_bound 0).1
  norm_num [pell] at h
  have he : fit (Real.sqrt 2) (-Real.pi/2) = fit (Real.sqrt 2) (Real.pi/2) := by
    rw [neg_div,frequency_fit_even]
  rw [he]
  have hzero : fit (Real.sqrt 2) 0 = 2 := by norm_num [fit]
  rw [hzero]
  linarith

end EMLExt
