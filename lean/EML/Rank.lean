import EML.Independence
import EML.Evaluation
import Mathlib.LinearAlgebra.FiniteDimensional

namespace EML

variable {m n : ℕ}

@[simp] theorem params_finrank : Module.finrank ℝ (Params m) = 6*m := by
  simp [Params, Module.finrank_pi_fintype, Module.finrank_pi, Nat.mul_comm]

theorem generator_kernel_finrank_lower {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Graph m n) (θ : Params m) (hlog : ∀ i, θ i e ≠ 0 ∨ θ i f ≠ 0)
    (L : Params m →ₗ[ℝ] V) (hann : ∀ s, L (generator G θ s) = 0) :
    2*m - G.exposed.card + (hiddenActive G θ).card ≤ Module.finrank ℝ (LinearMap.ker L) := by
  classical
  let v : GenIndex G θ → LinearMap.ker L := fun s => ⟨generator G θ s, hann s⟩
  have hv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (LinearMap.ker L).subtype
    exact generator_linearIndependent G θ hlog
  have hk := hv.fintype_card_le_finrank
  rw [genIndex_card] at hk
  exact hk

theorem generator_range_finrank_upper {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Graph m n) (θ : Params m) (hlog : ∀ i, θ i e ≠ 0 ∨ θ i f ≠ 0)
    (L : Params m →ₗ[ℝ] V) (hann : ∀ s, L (generator G θ s) = 0) :
    Module.finrank ℝ (LinearMap.range L) ≤ 4*m + G.exposed.card - (hiddenActive G θ).card := by
  have hk := generator_kernel_finrank_lower G θ hlog L hann
  have hn := L.finrank_range_add_finrank_ker
  rw [params_finrank] at hn
  have ho : G.exposed.card ≤ m := by simpa using G.exposed.card_le_univ
  omega

theorem hiddenActive_eq_compl (G : Graph m n) (θ : Params m)
    (hactive : ∀ i, i ∉ G.exposed → active θ i) : hiddenActive G θ = G.exposedᶜ := by
  classical
  ext i
  simp only [mem_hiddenActive, Finset.mem_compl]
  exact ⟨And.left, fun hi => ⟨hi, hactive i hi⟩⟩

theorem fullActive_generator_card (G : Graph m n) (θ : Params m)
    (hactive : ∀ i, i ∉ G.exposed → active θ i) :
    Fintype.card (GenIndex G θ) = 3*m - 2*G.exposed.card := by
  classical
  rw [genIndex_card, hiddenActive_eq_compl G θ hactive, Finset.card_compl]
  have ho : G.exposed.card ≤ m := by simpa using G.exposed.card_le_univ
  simp only [Fintype.card_fin]
  omega

theorem fullActive_range_finrank_upper {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Graph m n) (θ : Params m) (hlog : ∀ i, θ i e ≠ 0 ∨ θ i f ≠ 0)
    (hactive : ∀ i, i ∉ G.exposed → active θ i)
    (L : Params m →ₗ[ℝ] V) (hann : ∀ s, L (generator G θ s) = 0) :
    Module.finrank ℝ (LinearMap.range L) ≤ 3*m + 2*G.exposed.card := by
  have hr := generator_range_finrank_upper G θ hlog L hann
  rw [hiddenActive_eq_compl G θ hactive, Finset.card_compl] at hr
  have ho : G.exposed.card ≤ m := by simpa using G.exposed.card_le_univ
  simp only [Fintype.card_fin] at hr
  omega

theorem positiveDomain_generator_linearIndependent {N : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m)
    (hθ : positiveDomain G data θ) : LinearIndependent ℝ (generator G θ) :=
  generator_linearIndependent G θ (logPair_ne_zero G data hθ)

end EML
