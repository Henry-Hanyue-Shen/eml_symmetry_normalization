import EMLExt.PhaseSeed

noncomputable section
namespace EMLExt

def candidate (k : ℕ) : ℝ := phase/(4*k)
def outer (u v : ℝ) : ℝ := (u^2-1/2)^2+(v-u)^2+3*u/16
def objective (k : ℕ) (x y : ℝ) : ℝ := outer (feature (4*k) x) (feature (4*k) y)

theorem outer_identity (u v : ℝ) :
    outer u v+35/256 = (u+3/4)^2*((u-3/4)^2+1/8)+(v-u)^2 := by
  unfold outer
  ring

theorem outer_lower (u v : ℝ) : -35/256 ≤ outer u v := by
  have h := outer_identity u v
  have hp := mul_nonneg (sq_nonneg (u+3/4))
    (show 0 ≤ (u-3/4)^2+1/8 by positivity)
  linarith [sq_nonneg (v-u)]

theorem outer_diagonal_gap {u : ℝ} (hu : inUnit u) :
    outer u u+35/256 ≤ 4*(u+3/4)^2 := by
  have h := outer_identity u u
  have hb : (u-3/4)^2+1/8 ≤ 4 := by
    have hp := mul_nonneg (show 0 ≤ u+1 by linarith [hu.1])
      (show 0 ≤ 5/2-u by linarith [hu.2])
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg (u+3/4))
  nlinarith

theorem small_sine_error {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.sin t-t| ≤ t^3/4 := by
  have h := Real.sin_bound (x := t) (by simpa [abs_of_nonneg ht] using ht1)
  rw [abs_of_nonneg ht] at h
  have hp : t^4 ≤ t^3 := by
    have hm := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht 3)
    nlinarith
  have ha : |Real.sin t-t| ≤ |Real.sin t-(t-t^3/6)|+t^3/6 := by
    have hh := abs_add (Real.sin t-(t-t^3/6)) (-(t^3/6))
    have hz : |-(t^3/6)| = t^3/6 := by rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [hz] at hh
    convert hh using 1 <;> ring
  linarith [pow_nonneg ht 3]

theorem candidate_small {k : ℕ} (hk : 1024 ≤ k) :
    0 < candidate k ∧ candidate k ≤ 1/1024 := by
  have hkr : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 < 4*(k : ℝ) := by linarith
  constructor
  · exact div_pos (by norm_num [phase]) hn
  · change phase/(4*k) ≤ 1/1024
    apply (div_le_iff₀ hn).mpr
    norm_num [phase]
    linarith

theorem candidate_feature_error {k : ℕ} (hk : 1024 ≤ k) :
    |feature (4*k) (candidate k)+3/4| ≤ 1/500000 := by
  have hkr : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 < 4*(k : ℝ) := by linarith
  have hq := candidate_small hk
  have hq1 : candidate k ≤ 1 := by linarith [hq.2]
  have he := small_sine_error hq.1.le hq1
  have hqpow : (candidate k)^3 ≤ candidate k := by
    have hs : (candidate k)^2 ≤ 1 := by nlinarith [hq.1,hq.2]
    have hm := mul_le_mul_of_nonneg_left hs hq.1.le
    nlinarith
  have hsin : Real.sin (candidate k) ∈ Set.Icc (-1/2 : ℝ) (1/2) := by
    have ha := abs_le.mp he
    constructor <;> linarith [ha.1,ha.2,hq.1,hq.2]
  have hp : candidate k ∈ Set.Icc (-1/2 : ℝ) (1/2) :=
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hm := feature_rounding (ν := 4*k) hn.le hsin hp
  have hid : feature (4*k) (Real.sin (candidate k)) = Real.cos phase := by
    rw [← centralFeature_eq]
    unfold centralFeature
    rw [Real.arcsin_sin (by linarith [hq.1,Real.pi_pos])
      (by linarith [hq.2,Real.two_le_pi])]
    have hx : (4*(k : ℝ))*candidate k = phase := by
      unfold candidate
      field_simp
    rw [hx]
  rw [hid, abs_sub_comm (candidate k)] at hm
  have hsmall : 2*(4*(k : ℝ))*((candidate k)^3/4) ≤ 1/1000000 := by
    have hN : (4096 : ℝ) ≤ 4*k := by linarith
    have hN2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4096) hN 2
    calc
      _ = phase^3/(2*(4*(k : ℝ))^2) := by unfold candidate; field_simp; ring
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity : 0 < 2*(4*(k : ℝ))^2)).mpr
        norm_num [phase] at *
        nlinarith
  have hforce : |feature (4*k) (candidate k)-Real.cos phase| ≤ 1/1000000 :=
    hm.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans hsmall)
  have ha := abs_add (feature (4*k) (candidate k)-Real.cos phase) (Real.cos phase+3/4)
  have ht : |feature (4*k) (candidate k)+3/4| ≤
      |feature (4*k) (candidate k)-Real.cos phase|+|Real.cos phase+3/4| := by
    convert ha using 1 <;> ring
  linarith [phase_cos_bound]

theorem rational_global_bound {k : ℕ} (hk : 1024 ≤ k) (x y : ℝ) :
    objective k (candidate k) (candidate k) ≤ objective k x y + 1/62500000000 := by
  have hf := candidate_feature_error hk
  have hu := feature_range (4*k) (candidate k)
  have hg := outer_diagonal_gap hu
  have hl := outer_lower (feature (4*k) x) (feature (4*k) y)
  have hs : (feature (4*k) (candidate k)+3/4)^2 ≤ (1/500000 : ℝ)^2 := by
    have ha := abs_le.mp hf
    nlinarith [ha.1,ha.2]
  change outer (feature (4*k) (candidate k)) (feature (4*k) (candidate k)) ≤
    outer (feature (4*k) x) (feature (4*k) y)+_
  nlinarith

theorem actual_minimum {k : ℕ} (hk : 0 < k) :
    objective k (centralRecover k (-3/4)) (centralRecover k (-3/4)) = -35/256 := by
  unfold objective
  rw [central_recover hk (by constructor <;> norm_num)]
  norm_num [outer]

theorem feature_even (k : ℕ) (x : ℝ) : feature (4*k) (-x) = feature (4*k) x := by
  rw [← centralFeature_eq, ← centralFeature_eq]
  simp [centralFeature, Real.arcsin_neg, Real.cos_neg]

theorem strict_midpoint_violation {k : ℕ} (hk : 0 < k) :
    (objective k (centralRecover k (-3/4)) (centralRecover k (-3/4))+
     objective k (-centralRecover k (-3/4)) (-centralRecover k (-3/4)))/2 <
     objective k 0 0 := by
  have he : objective k (-centralRecover k (-3/4)) (-centralRecover k (-3/4)) =
      objective k (centralRecover k (-3/4)) (centralRecover k (-3/4)) := by
    unfold objective
    rw [feature_even]
  rw [he, actual_minimum hk]
  have hz : feature (4*k) 0 = 1 := by rw [← centralFeature_eq]; simp [centralFeature]
  norm_num [objective, hz, outer]

end EMLExt
