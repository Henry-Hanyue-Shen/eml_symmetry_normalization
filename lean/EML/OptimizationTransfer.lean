import EML.NormalizationTheorem
import EML.ActionSmoothness
import Mathlib.Topology.Order.Compact

set_option maxHeartbeats 1000000
noncomputable section
namespace EML

/-- Every feasible EML point has distinct equal-output points in every metric
neighborhood, even when the output constraint set has no regularity. -/
theorem arbitrarily_close_equal_output {m n N : ℕ} [NeZero m]
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m)
    (A : Set (Fin N → G.exposed → ℝ))
    (hp : positiveDomain G data θ) (hA : outputs G data θ ∈ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : Params m, ζ ≠ θ ∧ dist ζ θ < ε ∧ positiveDomain G data ζ ∧
      outputs G data ζ ∈ A ∧ outputs G data ζ = outputs G data θ := by
  let i : Fin m := 0
  have hc : Continuous (fun t : ℝ => X θ i t) := by
    have hp : Continuous (fun t : ℝ => (θ,t)) := continuous_const.prod_mk continuous_id
    have h := (contDiff_X (k := 1) i).continuous.comp hp
    simpa only [Function.comp_def] using h
  have hct : ContinuousAt (fun t : ℝ => X θ i t) 0 := hc.continuousAt
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hct ε hε
  have ht : dist (δ/2) (0:ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  refine ⟨X θ i (δ/2), ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hh := congrArg (fun ζ : Params m => ζ i c) heq
    simp only [X_c, ite_true] at hh
    linarith
  · simpa only [X_zero] using hnear ht
  · exact (positiveDomain_X_iff G data θ i _).mpr hp
  · simpa only [outputs, outputsWith_X] using hA
  · exact outputsWith_X Real.log G data θ i _

theorem no_strict_constrained_minimum {m n N : ℕ} [NeZero m]
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m)
    (A : Set (Fin N → G.exposed → ℝ)) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (hp : positiveDomain G data θ) (hA : outputs G data θ ∈ A) :
    ¬ ∃ ε > 0, ∀ ζ, positiveDomain G data ζ → outputs G data ζ ∈ A →
      ζ ≠ θ → dist ζ θ < ε → Φ (outputs G data θ) < Φ (outputs G data ζ) := by
  rintro ⟨ε,hε,hmin⟩
  obtain ⟨ζ,hne,hd,hpζ,hAζ,heq⟩ := arbitrarily_close_equal_output G data θ A hp hA hε
  have hh := hmin ζ hpζ hAζ hne hd
  rw [heq] at hh
  exact (lt_irrefl _ hh)

theorem no_strict_constrained_maximum {m n N : ℕ} [NeZero m]
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m)
    (A : Set (Fin N → G.exposed → ℝ)) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (hp : positiveDomain G data θ) (hA : outputs G data θ ∈ A) :
    ¬ ∃ ε > 0, ∀ ζ, positiveDomain G data ζ → outputs G data ζ ∈ A →
      ζ ≠ θ → dist ζ θ < ε → Φ (outputs G data ζ) < Φ (outputs G data θ) := by
  rintro ⟨ε,hε,hmax⟩
  obtain ⟨ζ,hne,hd,hpζ,hAζ,heq⟩ := arbitrarily_close_equal_output G data θ A hp hA hε
  have hh := hmax ζ hpζ hAζ hne hd
  rw [heq] at hh
  exact (lt_irrefl _ hh)

theorem normalized_value_image {m n N : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → ℝ) (K : Set (Params m))
    (hp : ∀ θ ∈ K, positiveDomain G data θ) (ha : ∀ θ ∈ K, fullyActive G θ) :
    (fun θ => Φ (outputs G data θ)) '' K =
      (fun θ => Φ (outputs G data θ)) '' (normalize G '' K) := by
  ext v
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    refine ⟨normalize G θ, ⟨θ,hθ,rfl⟩, ?_⟩
    exact congrArg Φ (normalization_theorem G data θ (hp θ hθ) (ha θ hθ)).2.1
  · rintro ⟨ζ,⟨θ,hθ,rfl⟩,rfl⟩
    refine ⟨θ,hθ,?_⟩
    exact (congrArg Φ (normalization_theorem G data θ (hp θ hθ) (ha θ hθ)).2.1).symm

/-- A compact original search has a minimizing original point whose normalized
representative minimizes the complete image with the same value. -/
theorem normalized_minimum {m n N : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → ℝ) (K : Set (Params m))
    (hK : IsCompact K) (hne : K.Nonempty)
    (hc : ContinuousOn (fun θ => Φ (outputs G data θ)) K)
    (hp : ∀ θ ∈ K, positiveDomain G data θ) (ha : ∀ θ ∈ K, fullyActive G θ) :
    ∃ θ ∈ K, IsMinOn (fun ζ => Φ (outputs G data ζ)) K θ ∧
      normalize G θ ∈ normalize G '' K ∧
      IsMinOn (fun ζ => Φ (outputs G data ζ)) (normalize G '' K) (normalize G θ) ∧
      Φ (outputs G data (normalize G θ)) = Φ (outputs G data θ) := by
  obtain ⟨θ,hθ,hmin⟩ := hK.exists_isMinOn hne hc
  have heq := (normalization_theorem G data θ (hp θ hθ) (ha θ hθ)).2.1
  refine ⟨θ,hθ,hmin,⟨θ,hθ,rfl⟩,?_,congrArg Φ heq⟩
  rintro ζ ⟨z,hz,rfl⟩
  change Φ (outputs G data (normalize G θ)) ≤ Φ (outputs G data (normalize G z))
  rw [heq, (normalization_theorem G data z (hp z hz) (ha z hz)).2.1]
  exact hmin hz

/-- Complete-image lower bounds and an original feasible lift give a global
regret bound in the original EML parameters. -/
theorem normalized_bound_transfer {m n N : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → ℝ) (K : Set (Params m))
    (hp : ∀ θ ∈ K, positiveDomain G data θ) (ha : ∀ θ ∈ K, fullyActive G θ)
    (θhat : Params m) (hhat : θhat ∈ K) (lower upper ε : ℝ)
    (hlo : ∀ ζ ∈ normalize G '' K, lower ≤ Φ (outputs G data ζ))
    (hup : Φ (outputs G data (normalize G θhat)) ≤ upper)
    (hgap : upper-lower ≤ ε) :
    θhat ∈ K ∧ ∀ θ ∈ K, Φ (outputs G data θhat) ≤ Φ (outputs G data θ) + ε := by
  refine ⟨hhat, ?_⟩
  intro θ hθ
  have hl := hlo (normalize G θ) ⟨θ,hθ,rfl⟩
  rw [(normalization_theorem G data θ (hp θ hθ) (ha θ hθ)).2.1] at hl
  rw [(normalization_theorem G data θhat (hp θhat hhat) (ha θhat hhat)).2.1] at hup
  linarith

end EML
