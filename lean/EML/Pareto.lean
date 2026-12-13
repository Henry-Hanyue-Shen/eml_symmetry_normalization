import EML.OptimizationTransfer

namespace EML

/-- Objective vectors with no feasible vector related to them by dominance. -/
def front {V : Type*} (dominates : V → V → Prop) (values : Set V) : Set V :=
  {v | v ∈ values ∧ ¬ ∃ w ∈ values, dominates w v}

def efficient {P V : Type*} (dominates : V → V → Prop)
    (objective : P → V) (K : Set P) (θ : P) : Prop :=
  θ ∈ K ∧ objective θ ∈ front dominates (objective '' K)

def paretoDominates {r : ℕ} (v w : Fin r → ℝ) : Prop :=
  (∀ j, v j ≤ w j) ∧ ∃ j, v j < w j

def weakDominates {r : ℕ} (v w : Fin r → ℝ) : Prop := ∀ j, v j < w j

theorem invariant_image {P V : Type*} (N : P → P) (f : P → V) (K : Set P)
    (h : ∀ θ ∈ K, f (N θ) = f θ) : f '' (N '' K) = f '' K := by
  ext v
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨θ, hθ, (h θ hθ).symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨N θ, ⟨θ, hθ, rfl⟩, h θ hθ⟩

theorem invariant_efficiency {P V : Type*} (N : P → P) (f : P → V)
    (K : Set P) (D : V → V → Prop) (h : ∀ θ ∈ K, f (N θ) = f θ)
    (θ : P) (hθ : θ ∈ K) :
    efficient D f K θ ↔ efficient D f (N '' K) (N θ) := by
  have hi := invariant_image N f K h
  simp only [efficient, hi, h θ hθ]
  exact ⟨fun hh => ⟨⟨θ,hθ,rfl⟩,hh.2⟩, fun hh => ⟨hθ,hh.2⟩⟩

theorem invariant_efficient_values {P V : Type*} (N : P → P) (f : P → V)
    (K : Set P) (D : V → V → Prop) (h : ∀ θ ∈ K, f (N θ) = f θ) :
    f '' {θ | efficient D f (N '' K) θ} = f '' {θ | efficient D f K θ} := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    obtain ⟨θ,hθ,rfl⟩ := hζ.1
    exact ⟨θ, (invariant_efficiency N f K D h θ hθ).mpr hζ, (h θ hθ).symm⟩
  · rintro ⟨θ,hθ,rfl⟩
    exact ⟨N θ, (invariant_efficiency N f K D h θ hθ.1).mp hθ, h θ hθ.1⟩

/-- Vector objectives on the complete normalized feasible image. -/
theorem normalized_objective_image {m n N : ℕ} [NeZero N] {V : Type*}
    (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → V) (K : Set (Params m))
    (hp : ∀ θ ∈ K, positiveDomain G data θ) (ha : ∀ θ ∈ K, fullyActive G θ) :
    (fun θ => Φ (outputs G data θ)) '' (normalize G '' K) =
      (fun θ => Φ (outputs G data θ)) '' K :=
  invariant_image (normalize G) _ K fun θ hθ =>
    congrArg Φ (normalization_theorem G data θ (hp θ hθ) (ha θ hθ)).2.1

/-- Theorem 3, for either componentwise dominance relation. -/
theorem normalized_pareto_transfer {m n N r : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → Fin r → ℝ) (K : Set (Params m))
    (hp : ∀ θ ∈ K, positiveDomain G data θ) (ha : ∀ θ ∈ K, fullyActive G θ)
    (D : (Fin r → ℝ) → (Fin r → ℝ) → Prop) :
    let f := fun θ => Φ (outputs G data θ)
    outputs G data '' (normalize G '' K) = outputs G data '' K ∧
    f '' (normalize G '' K) = f '' K ∧
    front D (f '' (normalize G '' K)) = front D (f '' K) ∧
    f '' {θ | efficient D f (normalize G '' K) θ} = f '' {θ | efficient D f K θ} ∧
    (∀ θ ∈ K, efficient D f K θ ↔ efficient D f (normalize G '' K) (normalize G θ)) ∧
    (∀ ζ θ, θ ∈ K → normalize G θ = ζ → efficient D f (normalize G '' K) ζ →
      efficient D f K θ) := by
  dsimp only
  have h : ∀ θ ∈ K, Φ (outputs G data (normalize G θ)) = Φ (outputs G data θ) :=
    fun θ hθ => congrArg Φ (normalization_theorem G data θ (hp θ hθ) (ha θ hθ)).2.1
  have hi := normalized_objective_image G data Φ K hp ha
  refine ⟨normalized_objective_image G data id K hp ha, hi, congrArg (front D) hi,
    invariant_efficient_values (normalize G) _ K D h, ?_, ?_⟩
  · exact fun θ hθ => invariant_efficiency (normalize G) _ K D h θ hθ
  · intro ζ θ hθ he hζ
    apply (invariant_efficiency (normalize G) _ K D h θ hθ).mpr
    simpa only [he] using hζ

theorem normalized_archive_indicator {m n N : ℕ} [NeZero N] {V W : Type*}
    (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → V) (D : Set (Params m))
    (hp : ∀ θ ∈ D, positiveDomain G data θ) (ha : ∀ θ ∈ D, fullyActive G θ)
    (indicator : Set V → W) :
    indicator ((fun θ => Φ (outputs G data θ)) '' (normalize G '' D)) =
      indicator ((fun θ => Φ (outputs G data θ)) '' D) :=
  congrArg indicator (normalized_objective_image G data Φ D hp ha)

/-- A score preserved by normalization transfers every complete-image bound. -/
theorem invariant_bound_transfer {P : Type*} (N : P → P) (L : P → ℝ) (K : Set P)
    (h : ∀ θ ∈ K, L (N θ) = L θ) (θhat : P) (hhat : θhat ∈ K)
    (lower upper ε : ℝ) (hl : ∀ ζ ∈ N '' K, lower ≤ L ζ)
    (hu : L (N θhat) ≤ upper) (hg : upper - lower ≤ ε) :
    ∀ θ ∈ K, L θhat ≤ L θ + ε := by
  intro θ hθ
  have hlo := hl (N θ) ⟨θ,hθ,rfl⟩
  rw [h θ hθ] at hlo
  rw [h θhat hhat] at hu
  linarith

end EML
