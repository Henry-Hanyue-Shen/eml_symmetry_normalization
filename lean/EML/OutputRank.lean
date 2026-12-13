import EML.Rank
import EML.DifferentialSymmetry

namespace EML

/-- The sampled EML output derivative has the stated kernel dimension. -/
theorem outputs_kernel_finrank_lower {m n N : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m)
    (hp : positiveDomain G data θ) :
    2*m - G.exposed.card + (hiddenActive G θ).card ≤
      Module.finrank ℝ (LinearMap.ker (fderiv ℝ (outputs G data) θ).toLinearMap) :=
  generator_kernel_finrank_lower G θ (logPair_ne_zero G data hp) _
    (outputs_fderiv_generator G data θ hp)

/-- The sampled EML output derivative has the stated rank upper bound. -/
theorem outputs_range_finrank_upper {m n N : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m)
    (hp : positiveDomain G data θ) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (outputs G data) θ).toLinearMap) ≤
      4*m + G.exposed.card - (hiddenActive G θ).card :=
  generator_range_finrank_upper G θ (logPair_ne_zero G data hp) _
    (outputs_fderiv_generator G data θ hp)

theorem outputs_fullActive_rank {m n N : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m)
    (hp : positiveDomain G data θ) (ha : ∀ i, i ∉ G.exposed → active θ i) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (outputs G data) θ).toLinearMap) ≤
      3*m + 2*G.exposed.card :=
  fullActive_range_finrank_upper G θ (logPair_ne_zero G data hp) ha _
    (outputs_fderiv_generator G data θ hp)

/-- Rank is bounded by both the observed-output count and the parameter count. -/
theorem outputs_rank_min {m n N : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m)
    (hp : positiveDomain G data θ) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (outputs G data) θ).toLinearMap) ≤
      min (N * G.exposed.card) (4*m + G.exposed.card - (hiddenActive G θ).card) := by
  classical
  apply le_min
  · have h := Submodule.finrank_le (LinearMap.range (fderiv ℝ (outputs G data) θ).toLinearMap)
    simpa [Module.finrank_pi, Module.finrank_pi_fintype] using h
  · exact outputs_range_finrank_upper G data θ hp

end EML
