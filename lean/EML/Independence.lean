import EML.Generators

namespace EML

variable {m n : ℕ}

private theorem isolate_coefficient (G : Graph m n) (θ : Params m)
    (w : GenIndex G θ → ℝ) (hzero : ∑ s, w s • generator G θ s = 0)
    (j : Fin m) (q : Fin 6) (focus : GenIndex G θ)
    (hfocus : genNode G θ focus = j)
    (hprior : ∀ s, (genNode G θ s).val < j.val → w s = 0)
    (hsame : ∀ s, genNode G θ s = j → s ≠ focus → w s * generator G θ s j q = 0) :
    w focus * generator G θ focus j q = 0 := by
  classical
  have heval : ∑ s, w s * generator G θ s j q = 0 := by
    simpa using congrArg (fun v : Params m => v j q) hzero
  rw [Finset.sum_eq_single focus] at heval
  · exact heval
  · intro s hs hne
    by_cases hnode : genNode G θ s = j
    · exact hsame s hnode hne
    · rcases lt_or_gt_of_ne (show (genNode G θ s).val ≠ j.val from
        fun h => hnode (Fin.ext h)) with hp | hp
      · simp [hprior s hp]
      · have hg := congrFun (generator_earlier G θ s j hp) q
        simp only [Pi.zero_apply] at hg
        rw [hg, mul_zero]
  · simp

theorem generator_linearIndependent (G : Graph m n) (θ : Params m)
    (hlog : ∀ i, θ i e ≠ 0 ∨ θ i f ≠ 0) :
    LinearIndependent ℝ (generator G θ) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro w hzero
  have hall : ∀ k : ℕ, ∀ j : Fin m, j.val = k →
      ∀ s : GenIndex G θ, genNode G θ s = j → w s = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      have hprior : ∀ s : GenIndex G θ, (genNode G θ s).val < j.val → w s = 0 := by
        intro s hs
        exact ih _ (by omega) (genNode G θ s) rfl s rfl
      have hX : w (Sum.inl j) = 0 := by
        have hx := isolate_coefficient G θ w hzero j c (Sum.inl j) rfl hprior (by
          intro s hnode hne
          rcases s with i | (⟨i, hi⟩ | ⟨i, hi⟩)
          · change i = j at hnode
            subst i
            exact (hne rfl).elim
          · change i = j at hnode
            subst i
            simp [generator, c, e, f]
          · change i = j at hnode
            subst i
            simp [generator, a, c, d])
        simpa [generator, a, c] using hx
      have hY : ∀ hi : j ∉ G.exposed, w (Sum.inr (Sum.inl ⟨j, hi⟩)) = 0 := by
        intro hi
        have hy (q : Fin 6) (hq : q = e ∨ q = f) :
            w (Sum.inr (Sum.inl ⟨j, hi⟩)) * Ygen G θ j j q = 0 := by
          apply isolate_coefficient G θ w hzero j q (Sum.inr (Sum.inl ⟨j, hi⟩)) rfl hprior
          intro s hnode hne
          rcases s with i | (⟨i, hh⟩ | ⟨i, hh⟩)
          · change i = j at hnode
            subst i
            simp [hX]
          · change i = j at hnode
            subst i
            exact (hne rfl).elim
          · change i = j at hnode
            subst i
            rcases hq with rfl | rfl <;> simp [generator, a, d, e, f]
        rcases hlog j with he | hf
        · have heq := hy e (Or.inl rfl)
          simp only [Ygen_self, if_pos rfl] at heq
          exact (mul_eq_zero.mp heq).resolve_right he
        · have heq := hy f (Or.inr rfl)
          simp [Ygen_self, e, f] at heq
          exact heq.resolve_right hf
      have hZ : ∀ hi : j ∈ hiddenActive G θ, w (Sum.inr (Sum.inr ⟨j, hi⟩)) = 0 := by
        intro hi
        have hz (q : Fin 6) (hq : q = a ∨ q = d) :
            w (Sum.inr (Sum.inr ⟨j, hi⟩)) * Zgen G θ j j q = 0 := by
          apply isolate_coefficient G θ w hzero j q (Sum.inr (Sum.inr ⟨j, hi⟩)) rfl hprior
          intro s hnode hne
          rcases s with i | (⟨i, hh⟩ | ⟨i, hh⟩)
          · change i = j at hnode
            subst i
            simp [hX]
          · change i = j at hnode
            subst i
            simp [hY hh]
          · change i = j at hnode
            subst i
            exact (hne rfl).elim
        rcases (mem_hiddenActive G θ j).mp hi |>.2 with ha | hd
        · have heq := hz a (Or.inl rfl)
          simp only [Zgen_self, if_pos rfl] at heq
          exact (mul_eq_zero.mp heq).resolve_right ha
        · have heq := hz d (Or.inr rfl)
          simp [Zgen_self, a, d] at heq
          exact heq.resolve_right hd
      intro s hnode
      rcases s with i | (⟨i, hi⟩ | ⟨i, hi⟩)
      · change i = j at hnode
        subst i
        exact hX
      · change i = j at hnode
        subst i
        exact hY hi
      · change i = j at hnode
        subst i
        exact hZ hi
  intro s
  exact hall _ (genNode G θ s) rfl s rfl

end EML
