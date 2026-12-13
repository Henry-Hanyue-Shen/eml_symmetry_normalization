import SymmetryGenerators

namespace KAEML
open EML
variable {m n : ℕ}

theorem act_logPairs (G : Graph m n) (g : Symmetry m) (θ : Params m) (hl : logPairs θ) :
    logPairs (act G g θ) := by
  intro i
  by_cases he : θ i e = 0
  · right
    have hf : θ i f ≠ 0 := by simpa [he] using hl i
    simpa [act_f, he] using mul_ne_zero (Real.exp_ne_zero (g i 1)) hf
  · left
    simpa [act_e] using mul_ne_zero
      (Real.exp_ne_zero (g i 1 - pick (G.right i) (fun j => g j 2))) he

theorem act_fullyActive (G : Graph m n) (g : Symmetry m) (θ : Params m) (ha : fullyActive G θ) :
    fullyActive G (act G g θ) := by
  intro i hi
  rcases ha i hi with h | h
  · left; simpa using mul_ne_zero (Real.exp_ne_zero (g i 2 - g i 0)) h
  · right; simpa using mul_ne_zero (Real.exp_ne_zero (g i 2)) h

theorem normalized_orbit_eq (G : Graph m n) (θ ζ : Params m)
    (hl : logPairs θ) (ha : fullyActive G θ) (hζ : normalized G ζ)
    (g : Symmetry m) (hg : Admissible G g) (he : act G g θ = ζ) : ζ = normalize G θ := by
  rcases normalize_orbit G θ hl ha with ⟨k,hk,hkθ⟩
  have hkg : Admissible G (g-k) := admissible_add G hg (admissible_neg G hk)
  have ht : act G (g-k) (normalize G θ) = ζ := by
    rw [←hkθ, act_add, show k+(g-k)=g by abel, he]
  have hzero := normalized_unique G (g-k) (normalize G θ) hkg
    (normalize_normalized G θ hl ha) (ht.symm ▸ hζ)
  rw [hzero, act_zero] at ht
  exact ht.symm

theorem normalize_invariant (G : Graph m n) (g : Symmetry m) (θ : Params m)
    (hg : Admissible G g) (hl : logPairs θ) (ha : fullyActive G θ) :
    normalize G (act G g θ) = normalize G θ := by
  have hl' := act_logPairs G g θ hl
  have ha' := act_fullyActive G g θ ha
  rcases normalize_orbit G (act G g θ) hl' ha' with ⟨h,hh,he⟩
  apply normalized_orbit_eq G θ _ hl ha (normalize_normalized G _ hl' ha')
    (g+h) (admissible_add G hg hh)
  rw [←act_add, he]

theorem act_free (G : Graph m n) (g : Symmetry m) (θ : Params m)
    (hg : Admissible G g) (hl : logPairs θ) (ha : fullyActive G θ)
    (he : act G g θ = θ) : g = 0 := by
  rcases normalize_orbit G θ hl ha with ⟨k,hk,hkθ⟩
  have ht : act G g (normalize G θ) = normalize G θ := by
    rw [←hkθ, act_comm, he]
  exact normalized_unique G g (normalize G θ) hg (normalize_normalized G θ hl ha)
    (ht.symm ▸ normalize_normalized G θ hl ha)

theorem unique_normalizing_symmetry (G : Graph m n) (θ : Params m)
    (hl : logPairs θ) (ha : fullyActive G θ) :
    ∃! g : Symmetry m, Admissible G g ∧ act G g θ = normalize G θ := by
  rcases normalize_orbit G θ hl ha with ⟨g,hg,he⟩
  refine ⟨g,⟨hg,he⟩,?_⟩
  intro h hh
  have hzero : h-g = 0 := by
    apply act_free G (h-g) θ (admissible_add G hh.1 (admissible_neg G hg)) hl ha
    have ht : act G (-g) (act G h θ) = θ := by
      rw [hh.2, ←he, act_add, add_neg_cancel, act_zero]
    simpa [act_add, sub_eq_add_neg] using ht
  exact sub_eq_zero.mp hzero

theorem orbit_iff_normalize_eq (G : Graph m n) (θ η : Params m)
    (hlθ : logPairs θ) (haθ : fullyActive G θ)
    (hlη : logPairs η) (haη : fullyActive G η) :
    (∃ g : Symmetry m, Admissible G g ∧ act G g θ = η) ↔ normalize G θ = normalize G η := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (normalize_invariant G g θ hg hlθ haθ).symm
  · intro hn
    rcases normalize_orbit G θ hlθ haθ with ⟨g,hg,he⟩
    rcases normalize_orbit G η hlη haη with ⟨h,hh,hf⟩
    refine ⟨g-h, admissible_add G hg (admissible_neg G hh), ?_⟩
    have ht : act G (-h) (act G g θ) = η := by
      rw [he, hn, ←hf, act_add, add_neg_cancel, act_zero]
    simpa [act_add, sub_eq_add_neg] using ht

def ValidOn (G : Graph m n) (D : Set (Fin n → ℝ)) (θ : Params m) : Prop :=
  ∀ x ∈ D, ∀ i, 0 < logArg G θ x i

/-- The same normalization defined from parameters preserves semantics on an arbitrary input set. -/
theorem normalize_uniform (G : Graph m n) (D : Set (Fin n → ℝ)) (θ : Params m)
    (hv : ValidOn G D θ) (ha : fullyActive G θ) :
    ValidOn G D (normalize G θ) ∧
      ∀ x ∈ D, ∀ i ∈ G.exposed, eval G (normalize G θ) x i = eval G θ x i := by
  have hs (x : Fin n → ℝ) (hx : x ∈ D) :=
    normalization_theorem G (fun _ : Fin 1 => x) θ (fun _ i => hv x hx i) ha
  constructor
  · intro x hx i; exact (hs x hx).1 0 i
  · intro x hx i hi
    exact congrFun (congrFun (hs x hx).2.1 0) ⟨i,hi⟩

end KAEML
