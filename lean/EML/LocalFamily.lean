import EML.LocalEmbedding
import EML.XZFamilyActions

namespace EML

variable {m n N : ℕ}

noncomputable def localEqualOutputFamily [NeZero N] (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (hp : positiveDomain G data θ) :
    LocalEmbeddingData (symmetryFamily G θ) 0 :=
  localEmbeddingOfInjective (symmetryFamily G θ) 0 (symmetryFamily_contDiff G θ)
    (symmetryFamily_deriv_injective G θ (logPair_ne_zero G data hp))

/-- A local k-dimensional smooth equal-output family for the exp/log DAG.
The chart, open domain, smooth linear left inverse and injectivity are constructed. -/
theorem local_equal_output_family [NeZero N] (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (hp : positiveDomain G data θ) :
    ∃ C : LocalEmbeddingData (symmetryFamily G θ) 0,
      C.chart C.center = θ ∧
      (∀ p ∈ C.source, positiveDomain G data (C.chart p) ∧
        outputs G data (C.chart p) = outputs G data θ) ∧
      Module.finrank ℝ (SymmetryCoords G θ) = 2*m-G.exposed.card+(hiddenActive G θ).card := by
  let C := localEqualOutputFamily G data θ hp
  refine ⟨C,?_,?_,?_⟩
  · simpa only [symmetryFamily_zero] using C.chart_center
  · intro p hpC
    obtain ⟨y,hy⟩ := C.chart_range p hpC
    rw [hy]
    exact runSymmetrys_semantics G data θ _ y θ hp
  · rw [Module.finrank_pi]
    exact genIndex_card G θ

noncomputable def localXZFamily (G : Graph m n) (θ : Params m) :
    LocalEmbeddingData (XZfamily G θ) 0 :=
  localEmbeddingOfInjective (XZfamily G θ) 0 (XZfamily_contDiff G θ)
    (XZfamily_deriv_injective G θ)

/-- The m+h dimensional local family is valid for arbitrary activation rho; in
particular it applies to the stabilized exp/log model at every parameter point. -/
theorem local_XZ_equal_output_family (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) :
    ∃ C : LocalEmbeddingData (XZfamily G θ) 0,
      C.chart C.center = θ ∧
      (∀ p ∈ C.source, outputsWith ρ G data (C.chart p) = outputsWith ρ G data θ) ∧
      Module.finrank ℝ (XZCoords G θ) = m+(hiddenActive G θ).card := by
  let C := localXZFamily G θ
  refine ⟨C,?_,?_,?_⟩
  · simpa only [XZfamily_zero] using C.chart_center
  · intro p hpC
    obtain ⟨y,hy⟩ := C.chart_range p hpC
    rw [hy]
    exact XZfamily_outputs ρ G data θ y
  · rw [Module.finrank_pi]
    exact XZIndex_card G θ

end EML
