import EML.Evaluation

namespace EML

theorem evalWith_contDiffAt {m n : ℕ} {k : WithTop ℕ∞} (ρ : ℝ → ℝ)
    (G : Graph m n) (θ : Params m) (x : Fin n → ℝ)
    (hρ : ∀ j, ContDiffAt ℝ k ρ (logArgWith ρ G θ x j)) (i : Fin m) :
    ContDiffAt ℝ k (fun θ' => evalWith ρ G θ' x i) θ := by
  have hcoord (j : Fin m) (r : Fin 6) : ContDiffAt ℝ k (fun θ' : Params m => θ' j r) θ :=
    (contDiff_apply_apply ℝ ℝ j r).contDiffAt
  induction i using (measure (fun i : Fin m => i.val)).wf.induction with
  | h i ih =>
    have hu : ContDiffAt ℝ k (fun θ' => operandWith ρ G θ' x (G.left i)) θ := by
      cases hi : G.left i with
      | inl r => exact contDiffAt_const
      | inr j => exact ih j (G.left_before i j hi)
    have hv : ContDiffAt ℝ k (fun θ' => operandWith ρ G θ' x (G.right i)) θ := by
      cases hi : G.right i with
      | inl r => exact contDiffAt_const
      | inr j => exact ih j (G.right_before i j hi)
    have hb := ((hcoord i e).mul hv).add (hcoord i f)
    have hc := ((hcoord i b).mul hu).add (hcoord i c)
    have ht := ((hcoord i a).mul hc.exp).add ((hcoord i d).mul ((hρ i).comp θ hb))
    have heq : (fun θ' => evalWith ρ G θ' x i) = fun θ' =>
        θ' i a * Real.exp (θ' i b * operandWith ρ G θ' x (G.left i) + θ' i c) +
        θ' i d * ρ (θ' i e * operandWith ρ G θ' x (G.right i) + θ' i f) := by
      funext θ'
      exact evalWith_eq ρ G θ' x i
    rw [heq]
    exact ht

theorem logArgWith_contDiffAt {m n : ℕ} {k : WithTop ℕ∞} (ρ : ℝ → ℝ)
    (G : Graph m n) (θ : Params m) (x : Fin n → ℝ)
    (hρ : ∀ j, ContDiffAt ℝ k ρ (logArgWith ρ G θ x j)) (i : Fin m) :
    ContDiffAt ℝ k (fun θ' => logArgWith ρ G θ' x i) θ := by
  have hv : ContDiffAt ℝ k (fun θ' => operandWith ρ G θ' x (G.right i)) θ := by
    cases G.right i with
    | inl r => exact contDiffAt_const
    | inr j => exact evalWith_contDiffAt ρ G θ x hρ j
  exact ((contDiff_apply_apply ℝ ℝ i e).contDiffAt.mul hv).add
    (contDiff_apply_apply ℝ ℝ i f).contDiffAt

theorem eval_contDiffAt {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (hp : ∀ i, 0 < logArg G θ x i) (i : Fin m) :
    ContDiffAt ℝ k (fun θ' => eval G θ' x i) θ :=
  evalWith_contDiffAt Real.log G θ x (fun j => Real.contDiffAt_log.mpr (ne_of_gt (hp j))) i

theorem logArg_contDiffAt {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (hp : ∀ i, 0 < logArg G θ x i) (i : Fin m) :
    ContDiffAt ℝ k (fun θ' => logArg G θ' x i) θ :=
  logArgWith_contDiffAt Real.log G θ x (fun j => Real.contDiffAt_log.mpr (ne_of_gt (hp j))) i

theorem outputs_contDiffAt {m n N : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (hp : positiveDomain G data θ) :
    ContDiffAt ℝ k (outputs G data) θ := by
  apply contDiffAt_pi.mpr
  intro s
  apply contDiffAt_pi.mpr
  intro i
  exact eval_contDiffAt G θ (data s) (hp s) i

theorem positiveDomain_isOpen {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) : IsOpen {θ | positiveDomain G data θ} := by
  rw [isOpen_iff_mem_nhds]
  intro θ hp
  have he (s : Fin N) (i : Fin m) : ∀ᶠ θ' in nhds θ, 0 < logArg G θ' (data s) i := by
    have hc := (logArg_contDiffAt (k := 1) G θ (data s) (hp s) i).continuousAt
    exact hc.eventually (lt_mem_nhds (hp s i))
  change ∀ᶠ θ' in nhds θ, ∀ s i, 0 < logArg G θ' (data s) i
  simpa only [Filter.eventually_all] using he

theorem outputs_contDiffOn {m n N : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) :
    ContDiffOn ℝ k (outputs G data) {θ | positiveDomain G data θ} :=
  fun θ hp => (outputs_contDiffAt G data θ hp).contDiffWithinAt

end EML
