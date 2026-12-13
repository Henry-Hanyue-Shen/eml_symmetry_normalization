import EML.AlternativeEvaluation

namespace EML

open scoped ContDiff

theorem operandAbsolute_contDiffAt {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (hp : absoluteRegular G θ x)
    (v : Sum (Fin n) (Fin m)) :
    ContDiffAt ℝ k (fun θ' => operandAbsolute G θ' x v) θ := by
  cases v with
  | inl j => exact contDiffAt_const
  | inr j => exact evalAbsolute_contDiffAt G θ x hp j

theorem logArgAbsolute_contDiffAt {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (hp : absoluteRegular G θ x) (i : Fin m) :
    ContDiffAt ℝ k (fun θ' => logArgAbsolute G θ' x i) θ := by
  have hv := operandAbsolute_contDiffAt (k := k) G θ x hp (G.right i)
  exact ((contDiff_apply_apply ℝ ℝ i e).contDiffAt.mul
    (contDiffAt_abs_of_nonzero hv (hp i).1)).add (contDiff_apply_apply ℝ ℝ i f).contDiffAt

theorem absoluteRegular_isOpen {m n : ℕ} (G : Graph m n) (x : Fin n → ℝ) :
    IsOpen {θ | absoluteRegular G θ x} := by
  rw [isOpen_iff_mem_nhds]
  intro θ hp
  have he (i : Fin m) : ∀ᶠ θ' in nhds θ,
      operandAbsolute G θ' x (G.right i) ≠ 0 ∧ logArgAbsolute G θ' x i ≠ 0 := by
    have hv := (operandAbsolute_contDiffAt (k := 1) G θ x hp (G.right i)).continuousAt
    have hb := (logArgAbsolute_contDiffAt (k := 1) G θ x hp i).continuousAt
    exact (hv.eventually (eventually_ne_nhds (hp i).1)).and
      (hb.eventually (eventually_ne_nhds (hp i).2))
  change ∀ᶠ θ' in nhds θ, ∀ i,
    operandAbsolute G θ' x (G.right i) ≠ 0 ∧ logArgAbsolute G θ' x i ≠ 0
  simpa only [Filter.eventually_all] using he

def absoluteSampleRegular {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) : Prop :=
  ∀ s, absoluteRegular G θ (data s)

theorem absoluteSampleRegular_isOpen {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) : IsOpen {θ | absoluteSampleRegular G data θ} := by
  simp only [absoluteSampleRegular, Set.setOf_forall]
  exact isOpen_iInter_of_finite (fun s => absoluteRegular_isOpen G (data s))

theorem outputsAbsolute_contDiffAt {m n N : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (hp : absoluteSampleRegular G data θ) :
    ContDiffAt ℝ k (outputsAbsolute G data) θ := by
  apply contDiffAt_pi.mpr
  intro s
  apply contDiffAt_pi.mpr
  intro i
  exact evalAbsolute_contDiffAt G θ (data s) (hp s) i

theorem outputsAbsolute_analyticOnNhd {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) :
    AnalyticOnNhd ℝ (outputsAbsolute G data) {θ | absoluteSampleRegular G data θ} :=
  fun θ hp => (outputsAbsolute_contDiffAt (k := ω) G data θ hp).analyticAt

end EML
