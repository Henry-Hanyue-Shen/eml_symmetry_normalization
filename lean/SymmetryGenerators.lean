import Symmetry

namespace KAEML
open EML
variable {m n : ℕ}

def gR (i : Fin m) (t : ℝ) : Symmetry m := fun j q => if q = 0 then (if j = i then t else 0) else 0
def gL (i : Fin m) (t : ℝ) : Symmetry m := fun j q => if q = 1 then (if j = i then t else 0) else 0
def gZ (i : Fin m) (t : ℝ) : Symmetry m := fun j q => if q = 2 then (if j = i then t else 0) else 0

@[simp] theorem pick_zero (v : Sum (Fin n) (Fin m)) : pick v (fun _ => 0) = 0 := by
  cases v <;> rfl

theorem pick_single (v : Sum (Fin n) (Fin m)) (i : Fin m) (t : ℝ) :
    pick v (fun j => if j = i then t else 0) = if v = .inr i then t else 0 := by
  cases v <;> simp [pick]

theorem pick_mul_single (v : Sum (Fin n) (Fin m)) (i : Fin m) (t : ℝ) (w : Fin m → ℝ) :
    pick v (fun j => w j * (if j = i then t else 0)) =
      if v = .inr i then w i * t else 0 := by
  cases v with
  | inl v => simp [pick]
  | inr j => by_cases h : j = i <;> simp [pick, h]

theorem act_r (G : Graph m n) (θ : Params m) (i : Fin m) (t : ℝ) :
    act G (gR i t) θ = X θ i t := by
  funext j q
  fin_cases q <;> simp [act, gR, a, b, c, d, e, f, X]
  all_goals split_ifs <;> simp_all

theorem act_l (G : Graph m n) (θ : Params m) (i : Fin m) (t : ℝ) :
    act G (gL i t) θ = Y G θ i t := by
  funext j q
  have hls := G.left_ne_self j
  have hrs := G.right_ne_self j
  fin_cases q <;> cases hl : G.left j <;> cases hr : G.right j <;>
    simp [act, gL, pick, hl, hr, a, b, c, d, e, f, Y] <;>
    split_ifs <;> simp_all <;> ring

theorem act_z (G : Graph m n) (θ : Params m) (i : Fin m) (t : ℝ) :
    act G (gZ i t) θ = Z G θ i t := by
  funext j q
  fin_cases q <;> simp [act, gZ, a, b, c, d, e, f, Z, Zscale, pick_single]
  all_goals split_ifs <;> simp_all [Real.exp_neg, div_eq_mul_inv, mul_comm]

theorem admissible_zero (G : Graph m n) : Admissible G 0 := by simp [Admissible]
theorem admissible_add (G : Graph m n) {g h : Symmetry m} (hg : Admissible G g)
    (hh : Admissible G h) : Admissible G (g+h) := by
  intro i hi; have h1 := hg i hi; have h2 := hh i hi; simp [h1, h2]
theorem admissible_neg (G : Graph m n) {g : Symmetry m} (hg : Admissible G g) :
    Admissible G (-g) := by intro i hi; have h1 := hg i hi; simp [h1]
theorem admissible_r (G : Graph m n) (i : Fin m) (t : ℝ) : Admissible G (gR i t) := by
  simp [Admissible, gR]
theorem admissible_l (G : Graph m n) (i : Fin m) (t : ℝ) (hi : i ∉ G.exposed) :
    Admissible G (gL i t) := by
  intro j hj; have hji : j ≠ i := by intro h; subst j; contradiction
  simp [gL, hji]
theorem admissible_z (G : Graph m n) (i : Fin m) (t : ℝ) (hi : i ∉ G.exposed) :
    Admissible G (gZ i t) := by
  intro j hj; have hji : j ≠ i := by intro h; subst j; contradiction
  simp [gZ, hji]

theorem normalizeAt_orbit (G : Graph m n) (θ : Params m) (i : Fin m)
    (ha : fullyActive G θ) :
    ∃ g : Symmetry m, Admissible G g ∧ act G g θ = normalizeAt G θ i := by
  classical
  by_cases hi : i ∈ G.exposed
  · refine ⟨gR i (-θ i c), admissible_r G _ _, ?_⟩
    simp [normalizeAt, hi, clearC, act_r]
  · let gx := gR i (-θ i c)
    let θx := clearC θ i
    let gy := gL i (Real.log ((Real.sqrt ((θx i e)^2 + (θx i f)^2))⁻¹))
    let θy := unitLog G θx i
    let s := (Real.sqrt ((θy i a)^2 + (θy i d)^2))⁻¹
    let gz := gZ i (Real.log s)
    have hya : active θy i := by simpa [θy, θx, unitLog] using clearC_active θ i (ha i hi)
    have hs : 0 < s := inv_sqrt_pair_pos hya
    refine ⟨(gx+gy)+gz, admissible_add G
      (admissible_add G (admissible_r G _ _) (admissible_l G _ _ hi))
      (admissible_z G _ _ hi), ?_⟩
    rw [← act_add, ← act_add]
    simp only [gx, gy, gz, act_r, act_l, act_z, Z, Real.exp_log hs]
    simp [normalizeAt, hi, unitAmp, unitLog, clearC, θx, θy, s]

theorem normalizePrefix_orbit (G : Graph m n) (θ : Params m)
    (hl : logPairs θ) (ha : fullyActive G θ) (k : ℕ) :
    ∃ g : Symmetry m, Admissible G g ∧ act G g θ = normalizePrefix G θ k := by
  induction k with
  | zero => exact ⟨0, admissible_zero G, act_zero G θ⟩
  | succ k ih =>
    rcases ih with ⟨g,hg,he⟩
    rw [normalizePrefix]
    split_ifs with hk
    · rcases normalizeAt_orbit G (normalizePrefix G θ k) ⟨k,hk⟩
        (normalizePrefix_invariants G θ hl ha k).2 with ⟨h,hh,hf⟩
      exact ⟨g+h, admissible_add G hg hh, by rw [←act_add, he, hf]⟩
    · exact ⟨g,hg,he⟩

theorem normalize_orbit (G : Graph m n) (θ : Params m) (hl : logPairs θ)
    (ha : fullyActive G θ) :
    ∃ g : Symmetry m, Admissible G g ∧ act G g θ = normalize G θ :=
  normalizePrefix_orbit G θ hl ha m

end KAEML
