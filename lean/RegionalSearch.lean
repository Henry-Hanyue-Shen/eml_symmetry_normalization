import RegionalBound

namespace KAEML.Regional
open EML
variable {m n : ℕ}

noncomputable def observable (G : Graph m n) (θ : Params m) (x : Fin n → ℝ) :
    {i : Fin m // i ∈ G.exposed} → ℝ := fun i => eval G θ x i.1

theorem normalize_observable (G : Graph m n) (L U θ : Params m) (x : Fin n → ℝ)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hb : RawBox L U θ) (hv : ∀ i, 0 < logArg G θ x i) :
    observable G (normalize G θ) x = observable G θ x := by
  have ha : fullyActive G θ := by
    intro i _; apply Or.inl
    intro hz
    have hh := (hb i).1 a (by simp [multiplicative])
    rw [hz,abs_zero] at hh
    linarith [hL i a (by simp [multiplicative])]
  have hn := (normalize_uniform G {x} θ (by
    intro y hy
    have he : y=x := by simpa using hy
    rw [he]
    exact hv) ha).2 x (by simp)
  funext i; exact hn i.1 i.2

/-- A regional rejection is a sound pruning step in a normalized global search.
    Remaining lower bounds transfer to the original exposed-output loss. -/
theorem pruning_global_lower (G : Graph m n) (L U : Params m) (x : Fin n → ℝ)
    (score : ({i : Fin m // i ∈ G.exposed} → ℝ) → ℝ)
    (C Z : Set (Params m)) (ell : ℝ)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hcover : ∀ θ, RawBox L U θ → (∀ i,0 < logArg G θ x i) → normalize G θ ∈ C)
    (hreject : ∀ θ, RawBox L U θ → normalize G θ ∉ Z)
    (hlower : ∀ ζ ∈ C \ Z, ell ≤ score (observable G ζ x)) :
    ∀ θ, RawBox L U θ → (∀ i,0 < logArg G θ x i) → ell ≤ score (observable G θ x) := by
  intro θ hb hv
  have hh := hlower (normalize G θ) ⟨hcover θ hb hv,hreject θ hb⟩
  rwa [normalize_observable G L U θ x hL hb hv] at hh

theorem pruned_minimum (G : Graph m n) (L U : Params m) (x : Fin n → ℝ)
    (score : ({i : Fin m // i ∈ G.exposed} → ℝ) → ℝ)
    (C Z : Set (Params m)) (ell : ℝ) (θstar : Params m)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hcover : ∀ θ, RawBox L U θ → (∀ i,0 < logArg G θ x i) → normalize G θ ∈ C)
    (hreject : ∀ θ, RawBox L U θ → normalize G θ ∉ Z)
    (hlower : ∀ ζ ∈ C \ Z, ell ≤ score (observable G ζ x))
    (hstar : RawBox L U θstar) (hvstar : ∀ i,0 < logArg G θstar x i)
    (hvalue : score (observable G θstar x)=ell) :
    IsLeast {v : ℝ | ∃ θ, RawBox L U θ ∧ (∀ i,0 < logArg G θ x i) ∧
      v=score (observable G θ x)} ell := by
  refine ⟨⟨θstar,hstar,hvstar,hvalue.symm⟩,?_⟩
  rintro v ⟨θ,hb,hv,rfl⟩
  exact pruning_global_lower G L U x score C Z ell hL hcover hreject hlower θ hb hv

end KAEML.Regional
