import EMLExt.ComplexBounds

noncomputable section
namespace EMLExt

/-- A strict supergrammar of finite cos-minus-acos trees: arbitrary finite
complex constants, free polynomial arithmetic, and even exp are allowed.
There is no division, Log, derivative, limit, or input-dependent syntax. -/
inductive Expr where
  | input : Expr
  | constant : ℂ → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | cos : Expr → Expr
  | acos : Expr → Expr
  | exp : Expr → Expr

def Expr.eval : Expr → ℂ → ℂ
  | .input, z => z
  | .constant c, _ => c
  | .add a b, z => a.eval z+b.eval z
  | .sub a b, z => a.eval z-b.eval z
  | .mul a b, z => a.eval z*b.eval z
  | .cos a, z => Complex.cos (a.eval z)
  | .acos a, z => acosC (a.eval z)
  | .exp a, z => Complex.exp (a.eval z)

def Expr.bound : Expr → ℝ → ℝ
  | .input, R => |R|
  | .constant c, _ => ‖c‖
  | .add a b, R => a.bound R+b.bound R
  | .sub a b, R => a.bound R+b.bound R
  | .mul a b, R => a.bound R*b.bound R
  | .cos a, R => Real.exp (a.bound R)
  | .acos a, R => 4*a.bound R+2+2*Real.pi
  | .exp a, R => Real.exp (a.bound R)

theorem Expr.bound_nonneg (e : Expr) (R : ℝ) : 0 ≤ e.bound R := by
  induction e with
  | input => exact abs_nonneg R
  | constant c => exact norm_nonneg c
  | add a b ha hb => exact add_nonneg ha hb
  | sub a b ha hb => exact add_nonneg ha hb
  | mul a b ha hb => exact mul_nonneg ha hb
  | cos a ha => exact (Real.exp_pos _).le
  | acos a ha => dsimp [bound]; linarith [Real.pi_pos]
  | exp a ha => exact (Real.exp_pos _).le

theorem Expr.eval_bound (e : Expr) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖e.eval z‖ ≤ e.bound R := by
  induction e with
  | input => exact hz.trans (le_abs_self R)
  | constant c => exact le_rfl
  | add a b ha hb => exact (norm_add_le _ _).trans (add_le_add ha hb)
  | sub a b ha hb => exact (norm_sub_le _ _).trans (add_le_add ha hb)
  | mul a b ha hb =>
      change ‖a.eval z*b.eval z‖ ≤ a.bound R*b.bound R
      rw [norm_mul]
      exact mul_le_mul ha hb (norm_nonneg _) (a.bound_nonneg R)
  | cos a ha => exact (cos_norm_le _).trans (Real.exp_le_exp.mpr ha)
  | acos a ha => exact (acosC_norm_le _).trans (by
      change 4*‖a.eval z‖+2+2*Real.pi ≤ 4*a.bound R+2+2*Real.pi
      linarith)
  | exp a ha => exact (exp_norm_le _).trans (Real.exp_le_exp.mpr ha)

/-- Any claimed uniform error on [delta,1] must at least pay the value
deficit at its near-pole endpoint. This is a resource-dependent bound. -/
theorem Expr.reciprocal_error_floor (e : Expr) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ⁻¹-e.bound 1 ≤ ‖(δ : ℂ)⁻¹-e.eval δ‖ := by
  have he := e.eval_bound (z := (δ : ℂ)) (R := 1)
    (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ] using hδ1)
  have ht := norm_add_le ((δ : ℂ)⁻¹-e.eval δ) (e.eval δ)
  rw [sub_add_cancel, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ] at ht
  linarith

/-- No single finite expression represents reciprocal throughout (0,1].
Arbitrary complex constants, including i, are already allowed. -/
theorem Expr.no_reciprocal (e : Expr) :
    ¬ ∀ x : ℝ, 0 < x → x ≤ 1 → e.eval x = (x : ℂ)⁻¹ := by
  intro h
  let B := e.bound 1
  have hB : 0 ≤ B := e.bound_nonneg 1
  let x : ℝ := (B+2)⁻¹
  have hx : 0 < x := inv_pos.mpr (by linarith)
  have hx1 : x ≤ 1 := by
    change (B+2)⁻¹ ≤ 1
    rw [inv_le_one₀ (by linarith : 0 < B+2)]
    linarith
  have herr := e.reciprocal_error_floor hx hx1
  rw [h x hx hx1, sub_self, norm_zero] at herr
  dsimp [x] at herr
  rw [inv_inv] at herr
  change B+2-B ≤ 0 at herr
  linarith

end EMLExt
