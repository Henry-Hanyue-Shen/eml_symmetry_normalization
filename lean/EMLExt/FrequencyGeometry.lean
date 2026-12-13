import EMLExt.GlobalFamily
import Mathlib.Algebra.Order.Floor

noncomputable section
namespace EMLExt

def fit (α t : ℝ) : ℝ := (Real.cos t)^2+(Real.cos (α*t))^2

theorem actual_sample_fit (t : ℝ) :
    (feature t (Real.cos 1))^2+(feature t (Real.cos (Real.sqrt 2)))^2 =
      fit (Real.sqrt 2) t := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg 2
  have hu : Real.sqrt 2 ≤ Real.pi := by nlinarith [Real.two_le_pi]
  unfold feature fit
  rw [Real.arccos_cos (by norm_num) (by linarith [Real.two_le_pi]),
      Real.arccos_cos hn hu]
  ring

theorem fit_nonneg (α t : ℝ) : 0 ≤ fit α t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sine_upper (x : ℝ) : |Real.sin x| ≤ |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (f' := Real.cos) (C := 1) (s := Set.univ)
    (fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt)
    (fun t _ => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one t)
    convex_univ (x := 0) (y := x) (by trivial) (by trivial)
  simpa only [Real.sin_zero, sub_zero, Real.norm_eq_abs, one_mul] using h

theorem sine_lower_third {x : ℝ} (hx : 0 ≤ x) (hxp : x ≤ Real.pi/2) :
    x ≤ 3*Real.sin x := by
  by_cases hx1 : x ≤ 1
  · have he := small_sine_error hx hx1
    have hs : x^3 ≤ x := by
      have hsq : x^2 ≤ 1 := by nlinarith
      have hm := mul_le_mul_of_nonneg_left hsq hx
      nlinarith
    have ha := abs_le.mp he
    linarith [ha.1]
  · have hm := Real.strictMonoOn_sin.monotoneOn
      (show (1 : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [Real.two_le_pi])
      (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [Real.pi_pos]) (by linarith : (1 : ℝ) ≤ x)
    have hb := Real.sin_bound (x := 1) (by norm_num)
    norm_num at hb
    have hl := abs_le.mp hb
    linarith [hl.1,Real.pi_le_four]

theorem abs_sine_lower {x : ℝ} (hx : |x| ≤ Real.pi/2) :
    |x| ≤ 3*|Real.sin x| := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx ⊢
    exact (sine_lower_third h hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  · have hn : 0 ≤ -x := by linarith
    have hb := sine_lower_third hn (by simpa [abs_of_neg (lt_of_not_ge h)] using hx)
    rw [Real.sin_neg] at hb
    have hh : -Real.sin x ≤ |Real.sin x| := neg_le_abs _
    rw [abs_of_neg (lt_of_not_ge h)]
    linarith

/-- A nearest odd half-period, together with a residual bound measured
by the cosine value and a bound on the integer bound size. -/
theorem nearest_odd (t : ℝ) : ∃ k : ℤ,
    |2*t/Real.pi-(2*(k : ℝ)+1)| ≤ 3*|Real.cos t| ∧
    |2*(k : ℝ)+1| ≤ |t|+1 := by
  let k : ℤ := ⌊t/Real.pi⌋
  let e : ℝ := t-((k : ℝ)+1/2)*Real.pi
  have hlo := Int.floor_le (t/Real.pi)
  have hhi := Int.lt_floor_add_one (t/Real.pi)
  change (k : ℝ) ≤ t/Real.pi at hlo
  change t/Real.pi < (k : ℝ)+1 at hhi
  have hl := (le_div_iff₀ Real.pi_pos).mp hlo
  have hu := (div_lt_iff₀ Real.pi_pos).mp hhi
  have he : |e| ≤ Real.pi/2 := by
    apply abs_le.mpr
    dsimp [e]
    constructor <;> nlinarith
  have ht : t = (e+Real.pi/2)+(k : ℝ)*Real.pi := by dsimp [e]; ring
  have hc : |Real.cos t| = |Real.sin e| := by
    conv_lhs => rw [ht, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]
    have hz : |(-1 : ℝ)^k| = 1 := by
      simpa only [Real.norm_eq_abs, abs_neg, abs_one, one_zpow] using norm_zpow (-1 : ℝ) k
    simp [abs_mul, hz]
  have hlower := abs_sine_lower he
  have hid : 2*t/Real.pi-(2*(k : ℝ)+1) = 2*e/Real.pi := by dsimp [e]; field_simp; ring
  have hres : |2*t/Real.pi-(2*(k : ℝ)+1)| ≤ 1 := by
    rw [hid, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith
  refine ⟨k, ?_, ?_⟩
  · rw [hid, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    apply (div_le_iff₀ Real.pi_pos).mpr
    rw [hc]
    have hp := mul_nonneg (abs_nonneg (Real.sin e)) (sub_nonneg.mpr Real.two_le_pi)
    nlinarith
  · have ha : |2*(k : ℝ)+1| ≤ |2*t/Real.pi|+|2*t/Real.pi-(2*(k : ℝ)+1)| := by
      convert abs_sub (2*t/Real.pi) (2*t/Real.pi-(2*(k : ℝ)+1)) using 1 <;> ring
    have hb : |2*t/Real.pi| ≤ |t| := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
      norm_num only [show |(2 : ℝ)| = 2 by norm_num]
      apply (div_le_iff₀ Real.pi_pos).mpr
      have hm := mul_le_mul_of_nonneg_left Real.two_le_pi (abs_nonneg t)
      nlinarith
    linarith

theorem odd_discriminant (m n : ℤ) :
    1 ≤ |(2*m+1)^2-2*(2*n+1)^2| := by
  have hn : (2*m+1)^2-2*(2*n+1)^2 ≠ 0 := by
    intro h
    have hh := congrArg (fun x : ℤ => x%2) h
    norm_num [Int.sub_emod,Int.add_emod,Int.mul_emod,pow_two] at hh
  have hp := abs_pos.mpr hn
  omega

end EMLExt
