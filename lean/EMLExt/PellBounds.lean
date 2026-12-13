import EMLExt.FrequencyGeometry

noncomputable section
namespace EMLExt

/-- The classical odd solutions of p^2 - 2q^2 = -1. -/
def pell : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 => let z := pell n; (3*z.1+4*z.2,2*z.1+3*z.2)

theorem pell_facts (n : ℕ) :
    1 ≤ (pell n).2 ∧ (pell n).2 ≤ (pell n).1 ∧
    (pell n).1 ≤ 2*(pell n).2 ∧
    (pell n).1^2-2*(pell n).2^2 = -1 ∧
    (∃ i j : ℤ, (pell n).1 = 2*i+1 ∧ (pell n).2 = 2*j+1) ∧
    (n : ℤ)+1 ≤ (pell n).2 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    obtain ⟨hq,hpq,hp2,hd,⟨i,j,hi,hj⟩,hg⟩ := ih
    dsimp [pell]
    refine ⟨by omega, by omega, by omega, by nlinarith [hd], ?_, ?_⟩
    · refine ⟨3*i+4*j+3,2*i+3*j+2,?_,?_⟩ <;> rw [hi,hj] <;> ring
    · push_cast
      omega

theorem cos_odd_half (j : ℤ) :
    Real.cos (Real.pi*(2*(j : ℝ)+1)/2) = 0 := by
  have h : Real.pi*(2*(j : ℝ)+1)/2 = Real.pi/2+(j : ℝ)*Real.pi := by ring
  rw [h,Real.cos_add_int_mul_pi,Real.cos_pi_div_two,mul_zero]

/-- Exact bounds use real arithmetic; the integer pair is the finite witness. -/
theorem pell_defect {p q : ℝ} (hq : 1 ≤ q) (hp : q ≤ p) (hp2 : p ≤ 2*q)
    (hd : p^2-2*q^2 = -1) :
    0 < Real.sqrt 2*q-p ∧
    (Real.sqrt 2*q-p)*(Real.sqrt 2*q+p) = 1 ∧
    (Real.sqrt 2*q-p)*q ≤ 1/2 ∧
    1/4 ≤ (Real.sqrt 2*q-p)*q := by
  have hs := Real.sqrt_nonneg 2
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsl : 1 ≤ Real.sqrt 2 := by nlinarith
  have hsu : Real.sqrt 2 ≤ 2 := by nlinarith
  have he : (Real.sqrt 2*q-p)*(Real.sqrt 2*q+p) = 1 := by nlinarith [hs2]
  have hl := mul_le_mul_of_nonneg_right hsl (by linarith : 0 ≤ q)
  have hu := mul_le_mul_of_nonneg_right hsu (by linarith : 0 ≤ q)
  have hpos : 0 < Real.sqrt 2*q-p := by
    by_contra h
    have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h)
      (by nlinarith : 0 ≤ Real.sqrt 2*q+p)
    linarith
  have hlo := mul_le_mul_of_nonneg_left (show 2*q ≤ Real.sqrt 2*q+p by linarith) hpos.le
  have hhi := mul_le_mul_of_nonneg_left (show Real.sqrt 2*q+p ≤ 4*q by linarith) hpos.le
  exact ⟨hpos,he,by nlinarith,by nlinarith⟩

theorem pell_loss_bound (n : ℕ) :
    let p : ℝ := (pell n).1
    let q : ℝ := (pell n).2
    q^2 * fit (Real.sqrt 2) (Real.pi*q/2) ≤ 1 ∧
    fit (p/q) (Real.pi*q/2) = 0 ∧
    1/4 ≤ |Real.sqrt 2-p/q| * q^2 ∧
    |Real.sqrt 2-p/q| * q^2 ≤ 1/2 := by
  dsimp only
  let p : ℝ := (pell n).1
  let q : ℝ := (pell n).2
  obtain ⟨hq,hpq,hp2,hd,⟨i,j,hi,hj⟩,_⟩ := pell_facts n
  have hqr : 1 ≤ q := by dsimp [q]; exact_mod_cast hq
  have hpqr : q ≤ p := by dsimp [p,q]; exact_mod_cast hpq
  have hp2r : p ≤ 2*q := by dsimp [p,q]; exact_mod_cast hp2
  have hdr : p^2-2*q^2 = -1 := by dsimp [p,q]; exact_mod_cast hd
  have hir : p = 2*(i : ℝ)+1 := by dsimp [p]; exact_mod_cast hi
  have hjr : q = 2*(j : ℝ)+1 := by dsimp [q]; exact_mod_cast hj
  have hq0 : q ≠ 0 := by linarith
  obtain ⟨hpos,he,hdu,hdl⟩ := pell_defect hqr hpqr hp2r hdr
  let d := Real.sqrt 2*q-p
  have hcosq : Real.cos (Real.pi*q/2) = 0 := by rw [hjr]; exact cos_odd_half j
  have hcosp : Real.cos (Real.pi*p/2) = 0 := by rw [hir]; exact cos_odd_half i
  have hcos : |Real.cos (Real.sqrt 2*(Real.pi*q/2))| ≤ 2*d := by
    have hid : Real.sqrt 2*(Real.pi*q/2) = Real.pi*d/2+Real.pi/2+(i : ℝ)*Real.pi := by
      dsimp [d]
      rw [hir]
      ring
    have hz : |(-1 : ℝ)^i| = 1 := by
      simpa only [Real.norm_eq_abs, abs_neg, abs_one, one_zpow] using norm_zpow (-1 : ℝ) i
    rw [hid,Real.cos_add_int_mul_pi,Real.cos_add_pi_div_two,abs_mul,hz,one_mul,abs_neg]
    have hb := sine_upper (Real.pi*d/2)
    have hangle : 0 ≤ Real.pi*d/2 := div_nonneg (mul_nonneg Real.pi_pos.le hpos.le) (by norm_num)
    rw [abs_of_nonneg hangle] at hb
    have hm := mul_le_mul_of_nonneg_right Real.pi_le_four hpos.le
    dsimp [d] at hb ⊢
    nlinarith only [hb,hm]
  have hdelta : |Real.sqrt 2-p/q| * q^2 = d*q := by
    have hid : Real.sqrt 2-p/q = d/q := by dsimp [d]; field_simp
    rw [hid,abs_of_pos (div_pos hpos (by linarith))]
    field_simp
    ring
  refine ⟨?_,?_,?_,?_⟩
  · change q^2*fit (Real.sqrt 2) (Real.pi*q/2) ≤ 1
    unfold fit
    rw [hcosq,zero_pow (by decide : 2 ≠ 0),zero_add]
    have hc := mul_le_mul_of_nonneg_left hcos (by linarith : 0 ≤ q)
    have ha : 0 ≤ q*|Real.cos (Real.sqrt 2*(Real.pi*q/2))| := by positivity
    have habs := sq_abs (Real.cos (Real.sqrt 2*(Real.pi*q/2)))
    change d*q ≤ 1/2 at hdu
    nlinarith [sq_nonneg (q*|Real.cos (Real.sqrt 2*(Real.pi*q/2))|-1)]
  · change fit (p/q) (Real.pi*q/2) = 0
    have hid : p/q*(Real.pi*q/2) = Real.pi*p/2 := by field_simp; ring
    simp only [fit,hcosq,hid,hcosp,zero_pow (by decide : 2 ≠ 0),zero_add]
  · change 1/4 ≤ |Real.sqrt 2-p/q| * q^2
    rw [hdelta]
    exact hdl
  · change |Real.sqrt 2-p/q| * q^2 ≤ 1/2
    rw [hdelta]
    exact hdu

end EMLExt
