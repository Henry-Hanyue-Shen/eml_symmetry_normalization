import RegionalBounds

namespace KAEML.Regional
open EML
open scoped BigOperators
variable {m n : ℕ}

noncomputable def childCoeff (v : Sum (Fin n) (Fin m)) (w : Fin m → ℝ) : Fin m → ℝ :=
  match v with
  | .inl _ => fun _ => 0
  | .inr j => fun k => if k=j then w k else 0

theorem childCoeff_dot (v : Sum (Fin n) (Fin m)) (w x : Fin m → ℝ) :
    dot (childCoeff v w) x = pick v (fun j => w j*x j) := by
  cases v <;> simp [dot,childCoeff,pick,ite_mul]

def sign (k : Fin 2) : ℝ := if k=0 then 1 else -1
noncomputable def offsetA (G : Graph m n) (ζ : Params m) (i : Fin m × Fin 2) : Fin m → ℝ :=
  fun j => sign i.2 * ζ i.1 e * childCoeff (G.right i.1) (fun k => ζ k d) j
noncomputable def offsetB (ζ : Params m) (i : Fin m × Fin 2) : ℝ := sign i.2 * ζ i.1 f

theorem offset_rows_sound (G : Graph m n) (L U ζ : Params m) (g : Symmetry m)
    (hb : RawBox L U (act G g ζ)) :
    ∀ i, dot (offsetA G ζ i) (fun j => g j 1) ≤ offsetB ζ i := by
  intro i
  have hf := (hb i.1).2.2
  rw [act_f] at hf
  have hc : ζ i.1 f = ζ i.1 e * pick (G.right i.1) (fun j => ζ j d*g j 1) := by
    have hz := (mul_eq_zero.mp hf).resolve_left (Real.exp_ne_zero _)
    linarith
  have he : dot (offsetA G ζ i) (fun j => g j 1) =
      sign i.2*ζ i.1 e * pick (G.right i.1) (fun j => ζ j d*g j 1) := by
    rw [←childCoeff_dot]
    simp [dot,offsetA,Finset.mul_sum,mul_assoc]
  rw [he]
  unfold offsetB
  rw [hc]; exact le_of_eq (by ring)

/-- A finite interval bound rejects the complete original normalized image,
    even before validity of any candidate has been decided. -/
theorem regional_offset_exclusion (G : Graph m n) (L U : Params m)
    (Z : Set (Params m)) (lam : Fin m × Fin 2 → ℝ) (M R : Fin m → ℝ) (B : ℝ)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hl : ∀ i, 0 ≤ lam i) (hM : ∀ j, 0 ≤ M j)
    (hbound : ∀ ζ ∈ Z, ∀ g : Symmetry m, RawBox L U (act G g ζ) → ∀ j, |g j 1| ≤ M j)
    (hb : ∀ ζ ∈ Z, dot lam (offsetB ζ) ≤ B)
    (hr : ∀ ζ ∈ Z, ∀ j, |∑ i,lam i*offsetA G ζ i j| ≤ R j)
    (hc : B+∑ j,M j*R j < 0) :
    ∀ θ : Params m, RawBox L U θ → normalize G θ ∉ Z := by
  intro θ hθ hz
  rcases raw_preimage_symmetry G L U (normalize G θ) θ hL hθ rfl with ⟨g,_,hg⟩
  have hraw : RawBox L U (act G g (normalize G θ)) := by rwa [hg]
  apply interval_bound (offsetA G (normalize G θ)) (offsetB (normalize G θ))
    lam M R B hl hM (hb _ hz) (hr _ hz) hc
  exact ⟨fun j => g j 1,hbound _ hz g hraw,offset_rows_sound G L U _ g hraw⟩

end KAEML.Regional
