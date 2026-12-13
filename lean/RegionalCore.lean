import SymmetryOneSided

namespace KAEML.Regional
open EML
open scoped BigOperators

noncomputable def dot {J : Type*} [Fintype J] (a x : J → ℝ) : ℝ := ∑ j, a j*x j

theorem residual_nonnegative {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (b lam : I → ℝ) (M x : J → ℝ)
    (hl : ∀ i, 0 ≤ lam i) (hx : ∀ j, |x j| ≤ M j)
    (hf : ∀ i, dot (A i) x ≤ b i) :
    0 ≤ dot lam b + ∑ j, M j * |∑ i, lam i*A i j| := by
  have hw : (∑ i, lam i*dot (A i) x) ≤ dot lam b :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hl i))
  have he : (∑ i, lam i*dot (A i) x) = ∑ j, (∑ i, lam i*A i j)*x j := by
    simp only [dot,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _; ring
  have hb : ∀ j, -(M j*|∑ i, lam i*A i j|) ≤ (∑ i, lam i*A i j)*x j := by
    intro j
    have h1 := neg_abs_le ((∑ i,lam i*A i j)*x j)
    have h2 := mul_le_mul_of_nonneg_left (hx j) (abs_nonneg (∑ i,lam i*A i j))
    rw [abs_mul] at h1
    nlinarith
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb j)
  rw [Finset.sum_neg_distrib] at hs
  rw [he] at hw
  linarith

theorem residual_bound {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (b lam : I → ℝ) (M : J → ℝ)
    (hl : ∀ i, 0 ≤ lam i)
    (hc : dot lam b + ∑ j, M j * |∑ i, lam i*A i j| < 0) :
    ¬∃ x : J → ℝ, (∀ j, |x j| ≤ M j) ∧ ∀ i, dot (A i) x ≤ b i := by
  rintro ⟨x,hx,hf⟩
  have := residual_nonnegative A b lam M x hl hx hf
  linarith

theorem interval_bound {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (b lam : I → ℝ) (M R : J → ℝ) (B : ℝ)
    (hl : ∀ i, 0 ≤ lam i) (hM : ∀ j, 0 ≤ M j)
    (hb : dot lam b ≤ B) (hr : ∀ j, |∑ i, lam i*A i j| ≤ R j)
    (hc : B + ∑ j, M j*R j < 0) :
    ¬∃ x : J → ℝ, (∀ j, |x j| ≤ M j) ∧ ∀ i, dot (A i) x ≤ b i := by
  apply residual_bound A b lam M hl
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hr j) (hM j))
  linarith

/-- The forward orbit theorem proves rejection from the regional bounds. -/
theorem raw_preimage_symmetry {m n : ℕ} (G : Graph m n) (L U ζ θ : Params m)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hb : RawBox L U θ) (hn : normalize G θ = ζ) :
    ∃ g : Symmetry m, Admissible G g ∧ act G g ζ = θ := by
  have hnz : ∀ i k, k ∈ multiplicative → θ i k ≠ 0 := by
    intro i k hk hz
    have hi := (hb i).1 k hk
    rw [hz,abs_zero] at hi
    linarith [hL i k hk]
  have hp : logPairs θ := fun i => Or.inl (hnz i e (by simp [multiplicative]))
  have ha : fullyActive G θ := fun i _ => Or.inl (hnz i a (by simp [multiplicative]))
  rcases normalize_orbit G θ hp ha with ⟨g,hg,he⟩
  refine ⟨-g,admissible_neg G hg,?_⟩
  rw [←hn,←he,act_add,add_neg_cancel,act_zero]

/-- A zero-slope exponential cut uses no numerical transcendental constant. -/
theorem signed_tangent_cut {m n : ℕ} (G : Graph m n) (ζ : Params m)
    (g : Symmetry m) (i : Fin m) (σ W : ℝ) (hW : 0 ≤ W)
    (h : W ≤ σ * act G g ζ i f) :
    W * (1-g i 1) ≤ σ * fCore G ζ g i := by
  have he : 1-g i 1 ≤ Real.exp (-g i 1) := by
    have := Real.add_one_le_exp (-g i 1); linarith
  exact (mul_le_mul_of_nonneg_left he hW).trans
    ((signed_offset_iff G ζ g i σ W).mp h)

end KAEML.Regional
