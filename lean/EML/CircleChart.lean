import EML.Generators
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace EML

noncomputable def circleX (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
noncomputable def circleY (t : ℝ) : ℝ := 2*t/(1+t^2)

theorem circle_den_pos (t : ℝ) : 0 < 1+t^2 := by positivity

theorem circle_norm (t : ℝ) : (circleX t)^2 + (circleY t)^2 = 1 := by
  have h := (circle_den_pos t).ne'
  unfold circleX circleY
  field_simp
  ring

theorem circle_hemisphere (t : ℝ) : 0 < 1+circleX t := by
  have h := circle_den_pos t
  have he : 1+circleX t = 2/(1+t^2) := by
    unfold circleX
    field_simp
    ring
  rw [he]
  positivity

theorem circle_left_inverse (t : ℝ) : circleY t / (1+circleX t) = t := by
  have h := (circle_den_pos t).ne'
  unfold circleX circleY
  field_simp
  ring

theorem circle_right_inverse {x y : ℝ} (hc : x^2+y^2=1) (hp : 0<1+x) :
    circleX (y/(1+x)) = x ∧ circleY (y/(1+x)) = y := by
  have hx : 1+x ≠ 0 := hp.ne'
  have hy : 1+(y/(1+x))^2 ≠ 0 := (circle_den_pos _).ne'
  constructor
  · unfold circleX
    field_simp
    nlinarith [sq_nonneg x]
  · unfold circleY
    field_simp
    linear_combination -y*(1+x)*hc

theorem circleX_contDiff : ContDiff ℝ ⊤ circleX := by
  unfold circleX
  apply ContDiff.div
  · exact contDiff_const.sub (contDiff_id.pow 2)
  · exact contDiff_const.add (contDiff_id.pow 2)
  · intro t
    exact (circle_den_pos t).ne'

theorem circleY_contDiff : ContDiff ℝ ⊤ circleY := by
  unfold circleY
  apply ContDiff.div
  · exact contDiff_const.mul contDiff_id
  · exact contDiff_const.add (contDiff_id.pow 2)
  · intro t
    exact (circle_den_pos t).ne'

theorem signed_circle_norm {s : ℝ} (hs : s^2 = 1) (t : ℝ) :
    (s*circleX t)^2 + (circleY t)^2 = 1 := by
  rw [mul_pow, hs, one_mul]
  exact circle_norm t

theorem signed_circle_hemisphere {s : ℝ} (hs : s^2=1) (t : ℝ) :
    0 < 1+s*(s*circleX t) := by
  have he : s*(s*circleX t) = circleX t := by
    calc
      s*(s*circleX t) = s^2*circleX t := by ring
      _ = circleX t := by rw [hs,one_mul]
  rw [he]
  exact circle_hemisphere t

theorem signed_circle_left_inverse {s : ℝ} (hs : s^2=1) (t : ℝ) :
    circleY t / (1+s*(s*circleX t)) = t := by
  have he : s*(s*circleX t) = circleX t := by
    calc
      s*(s*circleX t) = s^2*circleX t := by ring
      _ = circleX t := by rw [hs,one_mul]
  rw [he]
  exact circle_left_inverse t

theorem signed_circle_right_inverse {s x y : ℝ} (hs : s^2=1)
    (hc : x^2+y^2=1) (hp : 0<1+s*x) :
    s*circleX (y/(1+s*x)) = x ∧ circleY (y/(1+s*x)) = y := by
  have hc' : (s*x)^2+y^2=1 := by rw [mul_pow,hs,one_mul]; exact hc
  have hh := circle_right_inverse hc' hp
  refine ⟨?_,hh.2⟩
  rw [hh.1]
  calc
    s*(s*x) = s^2*x := by ring
    _ = x := by rw [hs,one_mul]

end EML
