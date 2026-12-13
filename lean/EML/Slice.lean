import EML.NormalizationTheorem
import EML.CircleChart
import EML.Rank
import EML.Smoothness
import Mathlib.Tactic.FunProp

namespace EML

variable {m n N : ℕ}

@[simp] theorem vec6_last (x0 x1 x2 x3 x4 x5 : ℝ) :
    (![x0,x1,x2,x3,x4,x5] : Fin 6 → ℝ) 5 = x5 := rfl

abbrev SliceCoords (G : Graph m n) :=
  (Fin m → ℝ) × (({i // i ∉ G.exposed} → Fin 2 → ℝ) × (G.exposed → Fin 4 → ℝ))

abbrev SliceSigns (m : ℕ) := Fin m → Fin 2 → ℝ

def validSigns (σ : SliceSigns m) : Prop := ∀ i r, (σ i r)^2 = 1

noncomputable def sliceChart (G : Graph m n) (σ : SliceSigns m) (p : SliceCoords G) : Params m :=
  fun i => if hi : i ∈ G.exposed then
      ![p.2.2 ⟨i,hi⟩ 0,p.1 i,0,p.2.2 ⟨i,hi⟩ 1,p.2.2 ⟨i,hi⟩ 2,p.2.2 ⟨i,hi⟩ 3]
    else
      ![σ i 0*circleX (p.2.1 ⟨i,hi⟩ 0),p.1 i,0,circleY (p.2.1 ⟨i,hi⟩ 0),
        σ i 1*circleX (p.2.1 ⟨i,hi⟩ 1),circleY (p.2.1 ⟨i,hi⟩ 1)]

noncomputable def sliceInverse (G : Graph m n) (σ : SliceSigns m) (θ : Params m) : SliceCoords G :=
  (fun i => θ i b,
    (fun i => ![θ i.val d / (1+σ i.val 0*θ i.val a),θ i.val f / (1+σ i.val 1*θ i.val e)],
     fun i => ![θ i.val a,θ i.val d,θ i.val e,θ i.val f]))

def sliceHemisphere (G : Graph m n) (σ : SliceSigns m) (θ : Params m) : Prop :=
  ∀ i, i ∉ G.exposed → 0 < 1+σ i 0*θ i a ∧ 0 < 1+σ i 1*θ i e

noncomputable def signsAt (θ : Params m) : SliceSigns m :=
  fun i r => if 0 ≤ θ i (if r=0 then a else e) then 1 else -1

theorem signsAt_valid (θ : Params m) : validSigns (signsAt θ) := by
  intro i r
  unfold signsAt
  split_ifs <;> norm_num

theorem signsAt_hemisphere (G : Graph m n) (θ : Params m) : sliceHemisphere G (signsAt θ) θ := by
  intro i hi
  constructor
  · simp only [signsAt, if_pos rfl]
    split_ifs <;> nlinarith
  · simp only [signsAt, show (1 : Fin 2) ≠ 0 by decide, if_false]
    split_ifs <;> nlinarith

theorem sliceChart_normalized (G : Graph m n) (σ : SliceSigns m)
    (hs : validSigns σ) (p : SliceCoords G) : normalized G (sliceChart G σ p) := by
  intro i
  by_cases hi : i ∈ G.exposed
  · simp [normalizedRow,sliceChart,hi,a,c,d,e,f]
  · simp only [normalizedRow,sliceChart,hi,dif_pos, dif_neg, c, a, d, e, f,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_four,vec6_last]
    exact ⟨rfl,fun _ => ⟨signed_circle_norm (hs i 1) _,signed_circle_norm (hs i 0) _⟩⟩

theorem sliceChart_hemisphere (G : Graph m n) (σ : SliceSigns m)
    (hs : validSigns σ) (p : SliceCoords G) : sliceHemisphere G σ (sliceChart G σ p) := by
  intro i hi
  simp only [sliceChart,hi,dif_pos, dif_neg,a,e,Matrix.cons_val_zero,Matrix.cons_val_four]
  exact ⟨signed_circle_hemisphere (hs i 0) _,signed_circle_hemisphere (hs i 1) _⟩

theorem sliceInverse_chart (G : Graph m n) (σ : SliceSigns m)
    (hs : validSigns σ) (p : SliceCoords G) : sliceInverse G σ (sliceChart G σ p) = p := by
  apply Prod.ext
  · funext i
    simp only [sliceInverse,sliceChart,b]
    split_ifs <;> rfl
  · apply Prod.ext
    · funext i r
      fin_cases r <;>
        simp [sliceInverse,sliceChart,i.property,a,d,e,f,signed_circle_left_inverse (hs i.val 0),
          signed_circle_left_inverse (hs i.val 1)]
    · funext i r
      fin_cases r <;> simp [sliceInverse,sliceChart,i.property,a,d,e,f]

theorem sliceChart_inverse (G : Graph m n) (σ : SliceSigns m)
    (hs : validSigns σ) (θ : Params m) (hn : normalized G θ)
    (hp : sliceHemisphere G σ θ) : sliceChart G σ (sliceInverse G σ θ) = θ := by
  funext i q
  have hc := (hn i).1
  by_cases hi : i ∈ G.exposed
  · fin_cases q <;> simp [sliceChart,sliceInverse,hi,a,b,c,d,e,f,hc]
  · have hnorm := (hn i).2 hi
    have hpos := hp i hi
    have ha := signed_circle_right_inverse (hs i 0) hnorm.2 hpos.1
    have he := signed_circle_right_inverse (hs i 1) hnorm.1 hpos.2
    fin_cases q <;> simp [sliceChart,sliceInverse,hi,a,b,c,d,e,f,hc,ha.1,ha.2,he.1,he.2]

theorem sliceCoords_finrank (G : Graph m n) :
    Module.finrank ℝ (SliceCoords G) = 3*m+2*G.exposed.card := by
  classical
  have ho : G.exposed.card ≤ m := by simpa using G.exposed.card_le_univ
  have hh : Fintype.card {i : Fin m // i ∉ G.exposed} = m-G.exposed.card := by
    simpa using Finset.card_compl G.exposed
  simp [SliceCoords,Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi,hh]
  omega

end EML
