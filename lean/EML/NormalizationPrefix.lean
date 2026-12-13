import EML.Normalization
import EML.ActionsProperties

namespace EML

variable {m n : ℕ}

def logPairs (θ : Params m) : Prop := ∀ i, θ i e ≠ 0 ∨ θ i f ≠ 0
def fullyActive (G : Graph m n) (θ : Params m) : Prop := ∀ i, i ∉ G.exposed → active θ i

theorem X_logPairs (θ : Params m) (i : Fin m) (t : ℝ) (h : logPairs θ) :
    logPairs (X θ i t) := by intro j; simpa using h j

theorem Y_logPairs (G : Graph m n) (θ : Params m) (i : Fin m) (t : ℝ)
    (h : logPairs θ) : logPairs (Y G θ i t) := by
  intro j
  rcases h j with he | hf
  · left
    simp only [Y_e]
    split_ifs <;> simp [he, Real.exp_ne_zero]
  · by_cases he : θ j e = 0
    · right
      simp only [Y_f, he, zero_mul, ite_self, sub_zero]
      split_ifs <;> simp [hf, Real.exp_ne_zero]
    · left
      simp only [Y_e]
      split_ifs <;> simp [he, Real.exp_ne_zero]

theorem Zscale_logPairs (G : Graph m n) (θ : Params m) (i : Fin m) (s : ℝ)
    (hs : s ≠ 0) (h : logPairs θ) : logPairs (Zscale G θ i s) := by
  intro j
  rcases h j with he | hf
  · left
    simp only [Zscale_e]
    split_ifs <;> simp [he, hs]
  · right
    simpa using hf

theorem unitAmp_scale_pos (G : Graph m n) (θ : Params m) (i : Fin m)
    (hi : active θ i) : 0 < (Real.sqrt ((θ i a)^2 + (θ i d)^2))⁻¹ :=
  inv_sqrt_pair_pos hi

theorem normalizeAt_invariants (G : Graph m n) (θ : Params m) (i : Fin m)
    (hl : logPairs θ) (ha : fullyActive G θ) :
    logPairs (normalizeAt G θ i) ∧ fullyActive G (normalizeAt G θ i) := by
  classical
  by_cases hi : i ∈ G.exposed
  · constructor
    · simpa [normalizeAt, hi, clearC] using X_logPairs θ i (-θ i c) hl
    · intro j hj
      simpa [normalizeAt, hi, clearC] using ha j hj
  · have hxa : active (clearC θ i) i := clearC_active θ i (ha i hi)
    have hya : active (unitLog G (clearC θ i) i) i := by simpa [unitLog] using hxa
    have hs := (unitAmp_scale_pos G _ i hya).ne'
    constructor
    · simp only [normalizeAt, hi, if_neg hi]
      apply Zscale_logPairs G _ i _ hs
      apply Y_logPairs G _ i _
      exact X_logPairs θ i _ hl
    · intro j hj
      have hj' : active (unitAmp G (unitLog G (clearC θ i) i) i) j := by
        rw [unitAmp, Zscale_active G _ i j hs]
        simpa [unitLog, clearC] using ha j hj
      simpa [normalizeAt, hi] using hj'

noncomputable def normalizePrefix (G : Graph m n) (θ : Params m) : ℕ → Params m
  | 0 => θ
  | k+1 => if h : k < m then normalizeAt G (normalizePrefix G θ k) ⟨k,h⟩
      else normalizePrefix G θ k

noncomputable def normalize (G : Graph m n) (θ : Params m) : Params m := normalizePrefix G θ m

theorem normalizePrefix_invariants (G : Graph m n) (θ : Params m)
    (hl : logPairs θ) (ha : fullyActive G θ) (k : ℕ) :
    logPairs (normalizePrefix G θ k) ∧ fullyActive G (normalizePrefix G θ k) := by
  induction k with
  | zero => exact ⟨hl,ha⟩
  | succ k ih =>
    rw [normalizePrefix]
    split_ifs with hk
    · exact normalizeAt_invariants G _ ⟨k,hk⟩ ih.1 ih.2
    · exact ih

theorem normalizePrefix_rows (G : Graph m n) (θ : Params m)
    (hl : logPairs θ) (ha : fullyActive G θ) (k : ℕ) :
    ∀ j : Fin m, j.val < k → normalizedRow G (normalizePrefix G θ k) j := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [normalizePrefix]
    split_ifs with hk
    · by_cases hjk : j.val < k
      · have hr := normalizeAt_before G (normalizePrefix G θ k) ⟨k,hk⟩ j hjk
        simpa only [normalizedRow, congrFun hr] using ih j hjk
      · have hje : j = (⟨k,hk⟩ : Fin m) := by apply Fin.ext; simp only; omega
        subst j
        have hh := normalizePrefix_invariants G θ hl ha k
        exact normalizeAt_row G _ ⟨k,hk⟩ (hh.1 _) (hh.2 _)
    · exact ih j (by omega)

theorem normalize_normalized (G : Graph m n) (θ : Params m)
    (hl : logPairs θ) (ha : fullyActive G θ) : normalized G (normalize G θ) := by
  intro j
  exact normalizePrefix_rows G θ hl ha m j j.isLt

end EML
