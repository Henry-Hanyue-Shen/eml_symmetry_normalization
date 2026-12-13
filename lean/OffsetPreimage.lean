import OffsetCompatibility
import SymmetryOneSided

namespace KAEML.OffsetStructure
open EML
variable {m n : ℕ}

/-- Exact regular, valid raw preimage criterion for a normalized candidate. -/
theorem zero_preimage_iff (G : Graph m n) (D : Set (Fin n → ℝ)) (ζ : Params m)
    (hn : normalized G ζ) (hv : ValidOn G D ζ)
    (hl : logPairs ζ) (ha : fullyActive G ζ)
    (hE : ∀ j, j ∉ G.exposed → HasParent G j → ζ (anchor G j) e ≠ 0)
    (hD : ∀ j, j ∉ G.exposed → HasParent G j → ζ j d ≠ 0) :
    (∃ θ : Params m, logPairs θ ∧ fullyActive G θ ∧ ValidOn G D θ ∧
      ZeroOffsets θ ∧ normalize G θ=ζ) ↔ Compatible G ζ := by
  rw [normalized_predicate_membership G D ζ ZeroOffsets hn hv hl ha]
  exact zero_orbit_iff_minors G ζ hE hD

/-- The explicit anchor symmetry gives the preimage. -/
theorem reconstructed_preimage (G : Graph m n) (D : Set (Fin n → ℝ)) (ζ : Params m)
    (hn : normalized G ζ) (hv : ValidOn G D ζ)
    (hl : logPairs ζ) (ha : fullyActive G ζ)
    (hE : ∀ j, j ∉ G.exposed → HasParent G j → ζ (anchor G j) e ≠ 0)
    (hD : ∀ j, j ∉ G.exposed → HasParent G j → ζ j d ≠ 0)
    (hc : AnchorCompatible G ζ) :
    let θ := act G (zeroSymmetry G ζ) ζ
    logPairs θ ∧ fullyActive G θ ∧ ValidOn G D θ ∧
      ZeroOffsets θ ∧ normalize G θ=ζ := by
  refine ⟨act_logPairs G _ ζ hl,act_fullyActive G _ ζ ha,
    act_validOn G D _ ζ hv,zeroSymmetry_zero G ζ hE hD hc,?_⟩
  rw [normalize_invariant G _ ζ (zeroSymmetry_admissible G ζ) hl ha]
  exact (normalized_orbit_eq G ζ ζ hl ha hn 0 (admissible_zero G) (act_zero G ζ)).symm

theorem reconstructed_outputs (G : Graph m n) (D : Set (Fin n → ℝ)) (ζ : Params m)
    (hv : ValidOn G D ζ) :
    ∀ x ∈ D, ∀ i ∈ G.exposed,
      eval G (act G (zeroSymmetry G ζ) ζ) x i=eval G ζ x i :=
  act_uniform_outputs G D _ ζ (zeroSymmetry_admissible G ζ) hv

end KAEML.OffsetStructure
