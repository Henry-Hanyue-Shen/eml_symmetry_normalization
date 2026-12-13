import EMLExt.ComplexBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace EMLExt

def inUnit (x : ℝ) : Prop := -1 ≤ x ∧ x ≤ 1
def feature (ν x : ℝ) : ℝ := Real.cos (ν*Real.arccos x)
def recover (ν y : ℝ) : ℝ := Real.cos (Real.arccos y/ν)

theorem feature_range (ν x : ℝ) : inUnit (feature ν x) :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem recover_range (ν y : ℝ) : inUnit (recover ν y) :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem feature_recover {ν y : ℝ} (hν : 1 ≤ ν) (hy : inUnit y) :
    feature ν (recover ν y) = y := by
  have hn : 0 < ν := by linarith
  have hlo : 0 ≤ Real.arccos y/ν := div_nonneg (Real.arccos_nonneg _) hn.le
  have hhi : Real.arccos y/ν ≤ Real.pi := by
    apply (div_le_iff₀ hn).mpr
    have ht := mul_le_mul_of_nonneg_left hν Real.pi_pos.le
    linarith [Real.arccos_le_pi y]
  unfold feature recover
  rw [Real.arccos_cos hlo hhi]
  have he : ν*(Real.arccos y/ν) = Real.arccos y := by field_simp
  rw [he, Real.cos_arccos hy.1 hy.2]

def cascade : List ℝ → ℝ → ℝ
  | [], x => x
  | ν::ns, x => feature ν (cascade ns x)

def cascadeRecover : List ℝ → ℝ → ℝ
  | [], y => y
  | ν::ns, y => cascadeRecover ns (recover ν y)

def admissible (ns : List ℝ) : Prop := ∀ ν ∈ ns, 1 ≤ ν

theorem cascade_range (ns : List ℝ) {x : ℝ} (hx : inUnit x) :
    inUnit (cascade ns x) := by
  cases ns with
  | nil => exact hx
  | cons ν ns => exact feature_range _ _

theorem cascadeRecover_range (ns : List ℝ) {y : ℝ} (hy : inUnit y) :
    inUnit (cascadeRecover ns y) := by
  induction ns generalizing y with
  | nil => exact hy
  | cons ν ns ih => exact ih (recover_range ν y)

theorem cascade_recover (ns : List ℝ) (hn : admissible ns)
    {y : ℝ} (hy : inUnit y) : cascade ns (cascadeRecover ns y) = y := by
  induction ns generalizing y with
  | nil => rfl
  | cons ν ns ih =>
      have hν : 1 ≤ ν := hn ν (by simp)
      have hns : admissible ns := fun a ha => hn a (by simp [ha])
      change feature ν (cascade ns (cascadeRecover ns (recover ν y))) = y
      rw [ih hns (recover_range ν y)]
      exact feature_recover hν hy

/-- The whole feasible value image is preserved for arbitrary coupling in the outer loss. The outer optimization remains to be solved. -/
theorem two_variable_global_transfer (a b : List ℝ)
    (ha : admissible a) (hb : admissible b) (Φ : ℝ → ℝ → ℝ)
    {u v : ℝ} (hu : inUnit u) (hv : inUnit v)
    (hmin : ∀ r s, inUnit r → inUnit s → Φ u v ≤ Φ r s) :
    inUnit (cascadeRecover a u) ∧ inUnit (cascadeRecover b v) ∧
    ∀ x y, inUnit x → inUnit y →
      Φ (cascade a (cascadeRecover a u)) (cascade b (cascadeRecover b v)) ≤
      Φ (cascade a x) (cascade b y) := by
  refine ⟨cascadeRecover_range a hu, cascadeRecover_range b hv, ?_⟩
  intro x y hx hy
  rw [cascade_recover a ha hu, cascade_recover b hb hv]
  exact hmin _ _ (cascade_range a hx) (cascade_range b hy)

end EMLExt
