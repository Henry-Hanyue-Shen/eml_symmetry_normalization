import EMLExt.Recovery
import InverseDeriv

noncomputable section
namespace EMLExt

def angle (x : ℝ) : ℝ := Real.arccos (1-2*x)

theorem angle_bounded (x : ℝ) : 0 ≤ angle x ∧ angle x ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem angle_derivative {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt angle (2/Real.sqrt (1-(1-2*x)^2)) x := by
  have ha := Real.hasDerivAt_arccos (x := 1-2*x) (by linarith) (by linarith)
  have hi : HasDerivAt (fun t : ℝ => 1-2*t) (-2) x := by
    convert ((hasDerivAt_id x).const_mul 2).const_sub 1 using 1 <;> ring
  convert ha.comp x hi using 1 <;> simp [angle, Function.comp_def] <;> ring

/-- One differentiation operation extends the grammar beyond cos/acos value expressions. -/
theorem derivative_recovers_reciprocal {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (1-x)*(deriv angle x)^2 = x⁻¹ := by
  rw [(angle_derivative hx hx1).deriv]
  have hp : 0 < 1-(1-2*x)^2 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
  have hs : (Real.sqrt (1-(1-2*x)^2))^2 = 1-(1-2*x)^2 :=
    Real.sq_sqrt hp.le
  have hn : Real.sqrt (1-(1-2*x)^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  field_simp
  nlinarith [hs]

end EMLExt
