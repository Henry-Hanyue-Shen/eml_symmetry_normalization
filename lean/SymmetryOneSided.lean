import SymmetryFeasible
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace KAEML
open EML
variable {m n : ℕ}

/-- Classical exponential-epigraph equivalence applied to the EML offset. -/
theorem offset_lower_iff (G : Graph m n) (ζ : Params m) (g : Symmetry m) (i : Fin m) (L : ℝ) :
    L ≤ act G g ζ i f ↔ L * Real.exp (-g i 1) ≤ fCore G ζ g i := by
  rw [act_f]
  change L ≤ Real.exp (g i 1) * fCore G ζ g i ↔ _
  rw [mul_comm (Real.exp (g i 1)), ←div_le_iff₀ (Real.exp_pos (g i 1))]
  simp [Real.exp_neg, div_eq_mul_inv, mul_comm]

theorem offset_upper_negative_iff (G : Graph m n) (ζ : Params m) (g : Symmetry m)
    (i : Fin m) (L : ℝ) :
    act G g ζ i f ≤ -L ↔ L * Real.exp (-g i 1) ≤ -fCore G ζ g i := by
  rw [act_f]
  change Real.exp (g i 1) * fCore G ζ g i ≤ -L ↔ _
  have hp := Real.exp_pos (g i 1)
  rw [←neg_le_neg_iff]
  rw [←mul_neg, mul_comm (Real.exp (g i 1)), ←div_le_iff₀ hp]
  simp [Real.exp_neg, div_eq_mul_inv, mul_comm]

theorem offset_nonnegative_iff (G : Graph m n) (ζ : Params m) (g : Symmetry m) (i : Fin m) :
    0 ≤ act G g ζ i f ↔ 0 ≤ fCore G ζ g i := by
  simpa using offset_lower_iff G ζ g i 0

theorem exp_epigraph_mix {L A B u v α β : ℝ} (hL : 0 ≤ L)
    (hA : L * Real.exp (-u) ≤ A) (hB : L * Real.exp (-v) ≤ B)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α+β=1) :
    L * Real.exp (-(α*u+β*v)) ≤ α*A+β*B := by
  have hj := convexOn_exp.2 (Set.mem_univ (-u)) (Set.mem_univ (-v)) hα hβ hs
  simp only [smul_eq_mul] at hj
  have he : -(α*u+β*v)=α*(-u)+β*(-v) := by ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hj hL
  have hmA := mul_le_mul_of_nonneg_left hA hα
  have hmB := mul_le_mul_of_nonneg_left hB hβ
  nlinarith

theorem offset_lower_convex (G : Graph m n) (ζ : Params m) (i : Fin m) (L : ℝ)
    (hL : 0 ≤ L) : Convex ℝ {g : Symmetry m | L ≤ act G g ζ i f} := by
  intro g hg h hh α β hα hβ hs
  apply (offset_lower_iff G ζ (α • g + β • h) i L).mpr
  rw [fCore_mix G ζ g h α β hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact exp_epigraph_mix hL ((offset_lower_iff G ζ g i L).mp hg)
    ((offset_lower_iff G ζ h i L).mp hh) hα hβ hs

def RawBody (L U θ : Params m) : Prop := ∀ i,
  (∀ k ∈ multiplicative, L i k ≤ |θ i k| ∧ |θ i k| ≤ U i k) ∧
  (L i c ≤ θ i c ∧ θ i c ≤ U i c)
def LinearBody (G : Graph m n) (L U ζ : Params m) (g : Symmetry m) : Prop := ∀ i,
  (∀ k ∈ multiplicative, Real.log (L i k / |ζ i k|) ≤ exponent G g i k ∧
    exponent G g i k ≤ Real.log (U i k / |ζ i k|)) ∧
  (L i c ≤ cCoord G ζ g i ∧ cCoord G ζ g i ≤ U i c)

def RawSigned (L U θ : Params m) (σ W : Fin m → ℝ) : Prop :=
  RawBody L U θ ∧ ∀ i, W i ≤ σ i * θ i f
def ConeLift (G : Graph m n) (L U ζ : Params m) (σ W : Fin m → ℝ) (g : Symmetry m) : Prop :=
  Admissible G g ∧ LinearBody G L U ζ g ∧
    ∀ i, W i * Real.exp (-g i 1) ≤ σ i * fCore G ζ g i

theorem signed_offset_iff (G : Graph m n) (ζ : Params m) (g : Symmetry m) (i : Fin m) (σ L : ℝ) :
    L ≤ σ * act G g ζ i f ↔ L * Real.exp (-g i 1) ≤ σ * fCore G ζ g i := by
  rw [act_f]
  change L ≤ σ * (Real.exp (g i 1) * fCore G ζ g i) ↔ _
  rw [show σ * (Real.exp (g i 1) * fCore G ζ g i) =
    (σ * fCore G ζ g i) * Real.exp (g i 1) by ring,
    ←div_le_iff₀ (Real.exp_pos (g i 1))]
  simp [Real.exp_neg, div_eq_mul_inv]

theorem body_iff (G : Graph m n) (L U ζ : Params m) (g : Symmetry m)
    (hζ : ∀ i k, k ∈ multiplicative → ζ i k ≠ 0)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hU : ∀ i k, k ∈ multiplicative → 0 < U i k) :
    RawBody L U (act G g ζ) ↔ LinearBody G L U ζ g := by
  unfold RawBody LinearBody
  apply forall_congr'; intro i
  apply and_congr
  · apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    rw [act_multiplicative G ζ g i k hk]
    exact exp_abs_band _ _ _ _ (hζ i k hk) (hL i k hk) (hU i k hk)
  · simp [act_c, cCoord]

theorem signed_lift_iff (G : Graph m n) (L U ζ : Params m) (σ W : Fin m → ℝ) (g : Symmetry m)
    (hζ : ∀ i k, k ∈ multiplicative → ζ i k ≠ 0)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hU : ∀ i k, k ∈ multiplicative → 0 < U i k) :
    (Admissible G g ∧ RawSigned L U (act G g ζ) σ W) ↔ ConeLift G L U ζ σ W g := by
  unfold RawSigned ConeLift
  rw [body_iff G L U ζ g hζ hL hU]
  simp only [signed_offset_iff]

theorem coneLift_convex (G : Graph m n) (L U ζ : Params m) (σ W : Fin m → ℝ)
    (hW : ∀ i, 0 ≤ W i) : Convex ℝ {g : Symmetry m | ConeLift G L U ζ σ W g} := by
  intro g hg h hh α β hα hβ hs
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hg' := hg.1 i hi; have hh' := hh.1 i hi
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg', hh']
  · intro i
    constructor
    · intro k hk; rw [exponent_mix]
      exact band_mix ((hg.2.1 i).1 k hk) ((hh.2.1 i).1 k hk) hα hβ hs
    · rw [cCoord_mix G ζ g h α β hs]
      exact band_mix (hg.2.1 i).2 (hh.2.1 i).2 hα hβ hs
  · intro i
    rw [fCore_mix G ζ g h α β hs]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hi := exp_epigraph_mix (hW i) (hg.2.2 i) (hh.2.2 i) hα hβ hs
    nlinarith

theorem normalized_predicate_membership (G : Graph m n) (D : Set (Fin n → ℝ))
    (ζ : Params m) (P : Params m → Prop) (hn : normalized G ζ) (hv : ValidOn G D ζ)
    (hlζ : logPairs ζ) (haζ : fullyActive G ζ) :
    (∃ θ : Params m, logPairs θ ∧ fullyActive G θ ∧ ValidOn G D θ ∧
      P θ ∧ normalize G θ = ζ) ↔
    ∃ g : Symmetry m, Admissible G g ∧ P (act G g ζ) := by
  constructor
  · rintro ⟨θ,hlθ,haθ,_,hb,he⟩
    rcases normalize_orbit G θ hlθ haθ with ⟨g,hg,hgθ⟩
    refine ⟨-g,admissible_neg G hg,?_⟩
    have ht : act G (-g) ζ = θ := by rw [←he,←hgθ,act_add,add_neg_cancel,act_zero]
    rwa [ht]
  · rintro ⟨g,hg,hb⟩
    refine ⟨act G g ζ,act_logPairs G g ζ hlζ,act_fullyActive G g ζ haζ,
      act_validOn G D g ζ hv,hb,?_⟩
    rw [normalize_invariant G g ζ hg hlζ haζ]
    exact (normalized_orbit_eq G ζ ζ hlζ haζ hn 0 (admissible_zero G) (act_zero G ζ)).symm

theorem signed_normalized_image_membership (G : Graph m n) (D : Set (Fin n → ℝ))
    (L U ζ : Params m) (σ W : Fin m → ℝ) (hn : normalized G ζ) (hv : ValidOn G D ζ)
    (hζ : ∀ i k, k ∈ multiplicative → ζ i k ≠ 0)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hU : ∀ i k, k ∈ multiplicative → 0 < U i k) :
    (∃ θ : Params m, logPairs θ ∧ fullyActive G θ ∧ ValidOn G D θ ∧
      RawSigned L U θ σ W ∧ normalize G θ = ζ) ↔
    ∃ g : Symmetry m, ConeLift G L U ζ σ W g := by
  have hlζ : logPairs ζ := fun i => Or.inl (hζ i e (by simp [multiplicative]))
  have haζ : fullyActive G ζ := fun i _ => Or.inl (hζ i a (by simp [multiplicative]))
  rw [normalized_predicate_membership G D ζ (fun θ => RawSigned L U θ σ W) hn hv hlζ haζ]
  apply exists_congr; intro g
  exact signed_lift_iff G L U ζ σ W g hζ hL hU

end KAEML
