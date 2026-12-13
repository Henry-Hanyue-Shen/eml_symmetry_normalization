import SymmetryLift
import Mathlib.Analysis.Convex.Basic

namespace KAEML
open EML
variable {m n : ℕ}

theorem exponent_mix (G : Graph m n) (g h : Symmetry m) (α β : ℝ) (i : Fin m) (k : Fin 6) :
    exponent G (α • g + β • h) i k = α * exponent G g i k + β * exponent G h i k := by
  unfold exponent
  split_ifs <;> cases hl : G.left i <;> cases hr : G.right i <;>
    simp [pick, hl, hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem cCoord_mix (G : Graph m n) (ζ : Params m) (g h : Symmetry m) (α β : ℝ)
    (hs : α+β=1) (i : Fin m) :
    cCoord G ζ (α • g + β • h) i = α * cCoord G ζ g i + β * cCoord G ζ h i := by
  cases hl : G.left i <;> simp [cCoord, pick, hl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    linear_combination -ζ i c * hs

theorem fCore_mix (G : Graph m n) (ζ : Params m) (g h : Symmetry m) (α β : ℝ)
    (hs : α+β=1) (i : Fin m) :
    fCore G ζ (α • g + β • h) i = α * fCore G ζ g i + β * fCore G ζ h i := by
  cases hr : G.right i <;> simp [fCore, pick, hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    linear_combination -ζ i f * hs

theorem band_mix {L U x y α β : ℝ} (hx : L ≤ x ∧ x ≤ U) (hy : L ≤ y ∧ y ≤ U)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α+β=1) :
    L ≤ α*x+β*y ∧ α*x+β*y ≤ U := by
  have hL : α*L+β*L=L := by rw [←add_mul,hs]; ring
  have hU : α*U+β*U=U := by rw [←add_mul,hs]; ring
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 hα, mul_le_mul_of_nonneg_left hy.1 hβ]
  · linarith [mul_le_mul_of_nonneg_left hx.2 hα, mul_le_mul_of_nonneg_left hy.2 hβ]

theorem linearBox_convex (G : Graph m n) (L U ζ : Params m) :
    Convex ℝ {g : Symmetry m | Admissible G g ∧ LinearBox G L U ζ g} := by
  intro g hg h hh α β hα hβ hs
  constructor
  · intro i hi
    have hg' := hg.1 i hi
    have hh' := hh.1 i hi
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg', hh']
  · intro i
    refine ⟨?_,?_,?_⟩
    · intro k hk
      rw [exponent_mix]
      exact band_mix ((hg.2 i).1 k hk) ((hh.2 i).1 k hk) hα hβ hs
    · rw [cCoord_mix G ζ g h α β hs]
      exact band_mix (hg.2 i).2.1 (hh.2 i).2.1 hα hβ hs
    · rw [fCore_mix G ζ g h α β hs, (hg.2 i).2.2, (hh.2 i).2.2]
      ring

/-- Exact complete normalized-image membership for the stated raw constraint class. -/
theorem normalized_image_membership (G : Graph m n) (D : Set (Fin n → ℝ))
    (L U ζ : Params m) (hn : normalized G ζ) (hv : ValidOn G D ζ)
    (hζ : ∀ i k, k ∈ multiplicative → ζ i k ≠ 0)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hU : ∀ i k, k ∈ multiplicative → 0 < U i k) :
    (∃ θ : Params m, logPairs θ ∧ fullyActive G θ ∧ ValidOn G D θ ∧
      RawBox L U θ ∧ normalize G θ = ζ) ↔
    ∃ g : Symmetry m, Admissible G g ∧ LinearBox G L U ζ g := by
  have hlζ : logPairs ζ := fun i => Or.inl (hζ i e (by simp [multiplicative]))
  have haζ : fullyActive G ζ := fun i _ => Or.inl (hζ i a (by simp [multiplicative]))
  constructor
  · rintro ⟨θ,hlθ,haθ,_,hb,he⟩
    rcases normalize_orbit G θ hlθ haθ with ⟨g,hg,hgθ⟩
    have ht : act G (-g) ζ = θ := by
      rw [←he, ←hgθ, act_add, add_neg_cancel, act_zero]
    refine ⟨-g,admissible_neg G hg,?_⟩
    apply (rawBox_iff_linearBox G L U ζ (-g) hζ hL hU).mp
    rwa [ht]
  · rintro ⟨g,hg,hb⟩
    refine ⟨act G g ζ, act_logPairs G g ζ hlζ, act_fullyActive G g ζ haζ,
      act_validOn G D g ζ hv,
      (rawBox_iff_linearBox G L U ζ g hζ hL hU).mpr hb, ?_⟩
    rw [normalize_invariant G g ζ hg hlζ haζ]
    exact (normalized_orbit_eq G ζ ζ hlζ haζ hn 0 (admissible_zero G) (act_zero G ζ)).symm

end KAEML
