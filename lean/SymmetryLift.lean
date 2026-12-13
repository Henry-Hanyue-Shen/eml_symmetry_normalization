import SymmetrySemantics

namespace KAEML
open EML
variable {m n : ℕ}

def multiplicative : Finset (Fin 6) := {a,b,d,e}
def RawBox (L U : Params m) (θ : Params m) : Prop := ∀ i,
  (∀ k ∈ multiplicative, L i k ≤ |θ i k| ∧ |θ i k| ≤ U i k) ∧
  (L i c ≤ θ i c ∧ θ i c ≤ U i c) ∧ θ i f = 0

def exponent (G : Graph m n) (g : Symmetry m) (i : Fin m) (k : Fin 6) : ℝ :=
  if k = a then g i 2 - g i 0
  else if k = b then -pick (G.left i) (fun j => g j 2)
  else if k = d then g i 2
  else g i 1 - pick (G.right i) (fun j => g j 2)

def cCoord (G : Graph m n) (ζ : Params m) (g : Symmetry m) (i : Fin m) : ℝ :=
  ζ i c + g i 0 - ζ i b * pick (G.left i) (fun j => ζ j d * g j 1)
def fCore (G : Graph m n) (ζ : Params m) (g : Symmetry m) (i : Fin m) : ℝ :=
  ζ i f - ζ i e * pick (G.right i) (fun j => ζ j d * g j 1)

def LinearBox (G : Graph m n) (L U ζ : Params m) (g : Symmetry m) : Prop := ∀ i,
  (∀ k ∈ multiplicative,
    Real.log (L i k / |ζ i k|) ≤ exponent G g i k ∧
    exponent G g i k ≤ Real.log (U i k / |ζ i k|)) ∧
  (L i c ≤ cCoord G ζ g i ∧ cCoord G ζ g i ≤ U i c) ∧ fCore G ζ g i = 0

theorem exp_abs_band (v t L U : ℝ) (hv : v ≠ 0) (hL : 0 < L) (hU : 0 < U) :
    (L ≤ |Real.exp t*v| ∧ |Real.exp t*v| ≤ U) ↔
    (Real.log (L/|v|) ≤ t ∧ t ≤ Real.log (U/|v|)) := by
  have hp : 0 < |v| := abs_pos.mpr hv
  rw [abs_mul, abs_of_pos (Real.exp_pos t),
    Real.log_le_iff_le_exp (div_pos hL hp), Real.le_log_iff_exp_le (div_pos hU hp)]
  exact and_congr (div_le_iff₀ hp).symm (le_div_iff₀ hp).symm

theorem act_multiplicative (G : Graph m n) (ζ : Params m) (g : Symmetry m)
    (i : Fin m) (k : Fin 6) (hk : k ∈ multiplicative) :
    act G g ζ i k = Real.exp (exponent G g i k) * ζ i k := by
  simp only [multiplicative, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [exponent, act_a, act_b, act_d, act_e, a, b, d, e]

/-- Exact membership normalization; no optimization or feasibility oracle is assumed. -/
theorem rawBox_iff_linearBox (G : Graph m n) (L U ζ : Params m) (g : Symmetry m)
    (hζ : ∀ i k, k ∈ multiplicative → ζ i k ≠ 0)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hU : ∀ i k, k ∈ multiplicative → 0 < U i k) :
    RawBox L U (act G g ζ) ↔ LinearBox G L U ζ g := by
  unfold RawBox LinearBox
  apply forall_congr'
  intro i
  apply and_congr
  · apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    rw [act_multiplicative G ζ g i k hk]
    exact exp_abs_band _ _ _ _ (hζ i k hk) (hL i k hk) (hU i k hk)
  · simp [act_c, act_f, cCoord, fCore, Real.exp_ne_zero]

theorem zero_offset_lift (G : Graph m n) (L U ζ : Params m)
    (hζ : ∀ i k, k ∈ multiplicative → ζ i k ≠ 0)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hU : ∀ i k, k ∈ multiplicative → 0 < U i k) :
    (∃ g : Symmetry m, Admissible G g ∧ RawBox L U (act G g ζ)) ↔
    (∃ g : Symmetry m, Admissible G g ∧ LinearBox G L U ζ g) := by
  apply exists_congr; intro g
  exact and_congr Iff.rfl (rawBox_iff_linearBox G L U ζ g hζ hL hU)

/-- A positive upper bound on an offset generally destroys convexity in symmetry coordinates. -/
theorem positive_upper_offset_counterexample :
    Real.exp 0 * (1-0 : ℝ) ≤ 1 ∧
    Real.exp (2*Real.log 2) * (1-3/4 : ℝ) ≤ 1 ∧
    1 < Real.exp (Real.log 2) * (1-3/8 : ℝ) := by
  have h2 : Real.exp (2*Real.log (2 : ℝ)) = 4 := by
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  rw [h2, Real.exp_log (by norm_num)]
  norm_num

end KAEML
