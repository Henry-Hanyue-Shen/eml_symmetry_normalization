import EML.Rank

namespace EML

variable {m n : ℕ}

abbrev XZIndex (G : Graph m n) (θ : Params m) := Sum (Fin m) {i // i ∈ hiddenActive G θ}

noncomputable def XZgenerator (G : Graph m n) (θ : Params m) : XZIndex G θ → Params m
  | .inl i => Xgen θ i
  | .inr i => Zgen G θ i.val

private def replaceLogOffset (θ : Params m) : Params m := fun i q => if q=f then 1 else θ i q

private theorem replaceLogOffset_active (G : Graph m n) (θ : Params m) :
    hiddenActive G (replaceLogOffset θ) = hiddenActive G θ := by
  classical
  ext i
  simp [mem_hiddenActive,replaceLogOffset,a,d,f]

private theorem Xgen_replaceLogOffset (θ : Params m) (i : Fin m) :
    Xgen (replaceLogOffset θ) i = Xgen θ i := by
  funext j q
  simp [Xgen,replaceLogOffset,a,f]

private theorem Zgen_replaceLogOffset (G : Graph m n) (θ : Params m) (i : Fin m) :
    Zgen G (replaceLogOffset θ) i = Zgen G θ i := by
  funext j q
  simp [Zgen,replaceLogOffset,a,b,d,e,f]

/-- X/Z independence requires amplitude activity at selected Z gates, but no log-pair condition. -/
theorem XZgenerator_linearIndependent (G : Graph m n) (θ : Params m) :
    LinearIndependent ℝ (XZgenerator G θ) := by
  classical
  let θ' := replaceLogOffset θ
  have hl : ∀ i, θ' i e ≠ 0 ∨ θ' i f ≠ 0 := by
    intro i
    right
    simp [θ',replaceLogOffset]
  let emb : XZIndex G θ → GenIndex G θ'
    | .inl i => .inl i
    | .inr i => .inr (.inr ⟨i.val,by simpa [θ',replaceLogOffset_active] using i.property⟩)
  have hemb : Function.Injective emb := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · simpa [emb] using h
    · simp [emb] at h
    · simp [emb] at h
    · simp only [emb,Sum.inr.injEq,Subtype.mk.injEq] at h
      exact congrArg Sum.inr (Subtype.ext h)
  have heq : (generator G θ') ∘ emb = XZgenerator G θ := by
    funext s
    rcases s with i | i
    · exact Xgen_replaceLogOffset θ i
    · exact Zgen_replaceLogOffset G θ i.val
  rw [← heq]
  exact (generator_linearIndependent G θ' hl).comp emb hemb

theorem XZIndex_card (G : Graph m n) (θ : Params m) :
    Fintype.card (XZIndex G θ) = m+(hiddenActive G θ).card := by
  classical
  simp only [XZIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]

theorem XZ_kernel_finrank_lower {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Graph m n) (θ : Params m) (L : Params m →ₗ[ℝ] V)
    (hann : ∀ s, L (XZgenerator G θ s) = 0) :
    m+(hiddenActive G θ).card ≤ Module.finrank ℝ (LinearMap.ker L) := by
  classical
  let v : XZIndex G θ → LinearMap.ker L := fun s => ⟨XZgenerator G θ s,hann s⟩
  have hv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (LinearMap.ker L).subtype
    exact XZgenerator_linearIndependent G θ
  have hk := hv.fintype_card_le_finrank
  rw [XZIndex_card] at hk
  exact hk

theorem XZ_range_finrank_upper {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Graph m n) (θ : Params m) (L : Params m →ₗ[ℝ] V)
    (hann : ∀ s, L (XZgenerator G θ s) = 0) :
    Module.finrank ℝ (LinearMap.range L) ≤ 5*m-(hiddenActive G θ).card := by
  have hk := XZ_kernel_finrank_lower G θ L hann
  have hr := L.finrank_range_add_finrank_ker
  rw [params_finrank] at hr
  omega

theorem XZ_fullActive_rank {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Graph m n) (θ : Params m) (ha : ∀ i, i ∉ G.exposed → active θ i)
    (L : Params m →ₗ[ℝ] V) (hann : ∀ s, L (XZgenerator G θ s) = 0) :
    Module.finrank ℝ (LinearMap.range L) ≤ 4*m+G.exposed.card := by
  have hr := XZ_range_finrank_upper G θ L hann
  rw [hiddenActive_eq_compl G θ ha,Finset.card_compl] at hr
  have ho : G.exposed.card ≤ m := by simpa using G.exposed.card_le_univ
  simp only [Fintype.card_fin] at hr
  omega

end EML
