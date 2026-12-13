import EML.NormalizationPrefix
import EML.DomainInvariance

namespace EML

variable {m n N : ℕ}

theorem normalizeAt_semantics (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) (i : Fin m) (hp : positiveDomain G data θ)
    (ha : fullyActive G θ) :
    positiveDomain G data (normalizeAt G θ i) ∧
      outputs G data (normalizeAt G θ i) = outputs G data θ := by
  classical
  have hx : positiveDomain G data (clearC θ i) := (positiveDomain_X_iff G data θ i _).mpr hp
  have hxo : outputs G data (clearC θ i) = outputs G data θ := outputsWith_X Real.log G data θ i _
  by_cases hi : i ∈ G.exposed
  · simpa [normalizeAt, hi] using And.intro hx hxo
  · have hy : positiveDomain G data (unitLog G (clearC θ i) i) := positiveDomain_Y G data _ i _ hx
    have hyo : outputs G data (unitLog G (clearC θ i) i) = outputs G data (clearC θ i) :=
      outputs_Y G data _ i _ hi hx
    have hya : active (unitLog G (clearC θ i) i) i := by
      simpa [unitLog] using clearC_active θ i (ha i hi)
    have hs := (unitAmp_scale_pos G _ i hya).ne'
    have hz : positiveDomain G data (unitAmp G (unitLog G (clearC θ i) i) i) :=
      (positiveDomain_Zscale_iff G data _ i hs).mpr hy
    have hzo : outputs G data (unitAmp G (unitLog G (clearC θ i) i) i) =
        outputs G data (unitLog G (clearC θ i) i) := outputsWith_Zscale Real.log G data _ i hs hi
    simpa [normalizeAt, hi] using And.intro hz (hzo.trans (hyo.trans hxo))

theorem normalizePrefix_semantics [NeZero N] (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) (hp : positiveDomain G data θ) (ha : fullyActive G θ) (k : ℕ) :
    positiveDomain G data (normalizePrefix G θ k) ∧
      outputs G data (normalizePrefix G θ k) = outputs G data θ := by
  have hl : logPairs θ := logPair_ne_zero G data hp
  induction k with
  | zero => exact ⟨hp,rfl⟩
  | succ k ih =>
    rw [normalizePrefix]
    split_ifs with hk
    · have h := normalizeAt_semantics G data _ ⟨k,hk⟩ ih.1
        (normalizePrefix_invariants G θ hl ha k).2
      exact ⟨h.1,h.2.trans ih.2⟩
    · exact ih

/-- Complete topological normalization on the positive-log DAG domain. -/
theorem normalization_theorem [NeZero N] (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) (hp : positiveDomain G data θ) (ha : fullyActive G θ) :
    positiveDomain G data (normalize G θ) ∧
      outputs G data (normalize G θ) = outputs G data θ ∧ normalized G (normalize G θ) := by
  have hs := normalizePrefix_semantics G data θ hp ha m
  exact ⟨hs.1,hs.2,normalize_normalized G θ (logPair_ne_zero G data hp) ha⟩

end EML
