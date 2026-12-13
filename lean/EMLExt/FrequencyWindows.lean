import EMLExt.FrequencyClosure

noncomputable section
namespace EMLExt

theorem pell_bracket {R : ℝ} (hR : 1 ≤ R) :
    ∃ n : ℕ, ((pell n).2 : ℝ) ≤ R ∧ R < 7*((pell n).2 : ℝ) := by
  have hex : ∃ n : ℕ, R < ((pell n).2 : ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_gt R
    have hg : (n : ℝ)+1 ≤ ((pell n).2 : ℝ) := by
      exact_mod_cast (pell_facts n).2.2.2.2.2
    exact ⟨n,by linarith⟩
  let k := Nat.find hex
  have hk : k ≠ 0 := by
    intro h
    have hspec : R < ((pell k).2 : ℝ) := Nat.find_spec hex
    rw [h] at hspec
    norm_num [pell] at hspec
    linarith
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hnlt : n < Nat.find hex := by change n < k; omega
  have hlo : ((pell n).2 : ℝ) ≤ R := le_of_not_gt (Nat.find_min hex hnlt)
  have hhi : R < ((pell (n+1)).2 : ℝ) := by
    have hspec : R < ((pell k).2 : ℝ) := Nat.find_spec hex
    simpa [hn] using hspec
  have hstep : (pell (n+1)).2 ≤ 7*(pell n).2 := by
    have hp := (pell_facts n).2.2.1
    dsimp [pell]
    omega
  have hstepr : ((pell (n+1)).2 : ℝ) ≤ 7*((pell n).2 : ℝ) := by exact_mod_cast hstep
  exact ⟨n,hlo,hhi.trans_le hstepr⟩

/-- Matching inverse-square dependence for every sufficiently large search window.
The constants are deliberately coarse; no sharp-constant claim is made. -/
theorem every_window_sandwich {T : ℝ} (hT : Real.pi/2 ≤ T) :
    ∃ t : ℝ, |t| ≤ T ∧
      (∀ u : ℝ, |u| ≤ T → fit (Real.sqrt 2) t ≤ fit (Real.sqrt 2) u) ∧
      1/(45*(4*T+3)^2) ≤ fit (Real.sqrt 2) t ∧
      fit (Real.sqrt 2) t ≤ 196/T^2 := by
  have hTpos : 0 < T := by linarith [Real.pi_pos]
  have hR : 1 ≤ 2*T/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith
  obtain ⟨n,hn,hu⟩ := pell_bracket hR
  let q : ℝ := (pell n).2
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (pell_facts n).1
  have ht : Real.pi*q/2 ≤ T := by
    have hh := (le_div_iff₀ Real.pi_pos).mp hn
    nlinarith only [hh]
  have hbig : T < 14*q := by
    have hh := (div_lt_iff₀ Real.pi_pos).mp hu
    have hp := mul_le_mul_of_nonneg_right Real.pi_le_four (show 0 ≤ 7*q by positivity)
    nlinarith only [hh,hp]
  have hbound := (pell_loss_bound n).1
  change q^2*fit (Real.sqrt 2) (Real.pi*q/2) ≤ 1 at hbound
  have hf := fit_nonneg (Real.sqrt 2) (Real.pi*q/2)
  have hsq : T^2 ≤ 196*q^2 := by nlinarith only [hTpos,hbig,sq_nonneg (T-14*q)]
  have hm := mul_le_mul_of_nonneg_right hsq hf
  have hup : fit (Real.sqrt 2) (Real.pi*q/2) ≤ 196/T^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hTpos)).mpr
    nlinarith only [hm,hbound]
  obtain ⟨t,hmem,hmin⟩ := window_minimum (Real.sqrt 2) T hTpos.le
  refine ⟨t,hmem,hmin,frequency_window_lower hTpos.le hmem,?_⟩
  have hfeas : |Real.pi*q/2| ≤ T := by rw [abs_of_nonneg (by positivity)]; exact ht
  exact (hmin _ hfeas).trans hup

end EMLExt
