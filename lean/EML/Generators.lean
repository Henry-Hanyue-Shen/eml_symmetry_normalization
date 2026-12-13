import EML.Parameters
import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace EML

variable {m n : ℕ}

def Xgen (θ : Params m) (i : Fin m) : Params m :=
  fun j q => if j = i then (if q = a then -θ i a else if q = c then 1 else 0) else 0

noncomputable def Ygen (G : Graph m n) (θ : Params m) (i : Fin m) : Params m :=
  fun j q =>
    (if j = i then (if q = e then θ i e else if q = f then θ i f else 0) else 0) +
    (if G.left j = Sum.inr i ∧ q = c then -θ i d * θ j b else 0) +
    (if G.right j = Sum.inr i ∧ q = f then -θ i d * θ j e else 0)

noncomputable def Zgen (G : Graph m n) (θ : Params m) (i : Fin m) : Params m :=
  fun j q =>
    (if j = i then (if q = a then θ i a else if q = d then θ i d else 0) else 0) +
    (if G.left j = Sum.inr i ∧ q = b then -θ j b else 0) +
    (if G.right j = Sum.inr i ∧ q = e then -θ j e else 0)

theorem Graph.left_not_self (G : Graph m n) (i : Fin m) : G.left i ≠ Sum.inr i :=
  fun h => (Nat.lt_irrefl _ (G.left_before i i h))

theorem Graph.right_not_self (G : Graph m n) (i : Fin m) : G.right i ≠ Sum.inr i :=
  fun h => (Nat.lt_irrefl _ (G.right_before i i h))

@[simp] theorem Xgen_self (θ : Params m) (i : Fin m) (q : Fin 6) :
    Xgen θ i i q = if q = a then -θ i a else if q = c then 1 else 0 := by
  simp [Xgen]

@[simp] theorem Ygen_self (G : Graph m n) (θ : Params m) (i : Fin m) (q : Fin 6) :
    Ygen G θ i i q = if q = e then θ i e else if q = f then θ i f else 0 := by
  simp [Ygen, G.left_not_self, G.right_not_self]

@[simp] theorem Zgen_self (G : Graph m n) (θ : Params m) (i : Fin m) (q : Fin 6) :
    Zgen G θ i i q = if q = a then θ i a else if q = d then θ i d else 0 := by
  simp [Zgen, G.left_not_self, G.right_not_self]

theorem Xgen_earlier (θ : Params m) (i j : Fin m) (h : j.val < i.val) :
    Xgen θ i j = 0 := by
  have hne : j ≠ i := by intro he; subst j; exact Nat.lt_irrefl _ h
  funext q
  simp [Xgen, hne]

theorem Ygen_earlier (G : Graph m n) (θ : Params m) (i j : Fin m)
    (h : j.val < i.val) : Ygen G θ i j = 0 := by
  have hne : j ≠ i := by intro he; subst j; exact Nat.lt_irrefl _ h
  have hl : G.left j ≠ Sum.inr i := by intro he; have := G.left_before j i he; omega
  have hr : G.right j ≠ Sum.inr i := by intro he; have := G.right_before j i he; omega
  funext q
  simp [Ygen, hne, hl, hr]

theorem Zgen_earlier (G : Graph m n) (θ : Params m) (i j : Fin m)
    (h : j.val < i.val) : Zgen G θ i j = 0 := by
  have hne : j ≠ i := by intro he; subst j; exact Nat.lt_irrefl _ h
  have hl : G.left j ≠ Sum.inr i := by intro he; have := G.left_before j i he; omega
  have hr : G.right j ≠ Sum.inr i := by intro he; have := G.right_before j i he; omega
  funext q
  simp [Zgen, hne, hl, hr]

abbrev GenIndex (G : Graph m n) (θ : Params m) :=
  Sum (Fin m) (Sum {i // i ∉ G.exposed} {i // i ∈ hiddenActive G θ})

noncomputable def generator (G : Graph m n) (θ : Params m) : GenIndex G θ → Params m
  | Sum.inl i => Xgen θ i
  | Sum.inr (Sum.inl i) => Ygen G θ i.val
  | Sum.inr (Sum.inr i) => Zgen G θ i.val

def genNode (G : Graph m n) (θ : Params m) : GenIndex G θ → Fin m
  | Sum.inl i => i
  | Sum.inr (Sum.inl i) => i.val
  | Sum.inr (Sum.inr i) => i.val

theorem generator_earlier (G : Graph m n) (θ : Params m) (s : GenIndex G θ)
    (j : Fin m) (h : j.val < (genNode G θ s).val) : generator G θ s j = 0 := by
  rcases s with i | (i | i)
  · exact Xgen_earlier θ i j h
  · exact Ygen_earlier G θ i.val j h
  · exact Zgen_earlier G θ i.val j h

@[simp] theorem mem_hiddenActive (G : Graph m n) (θ : Params m) (i : Fin m) :
    i ∈ hiddenActive G θ ↔ i ∉ G.exposed ∧ (θ i a ≠ 0 ∨ θ i d ≠ 0) := by
  classical
  simp [hiddenActive]

theorem genIndex_card (G : Graph m n) (θ : Params m) :
    Fintype.card (GenIndex G θ) = 2*m - G.exposed.card + (hiddenActive G θ).card := by
  classical
  have ho : G.exposed.card ≤ m := by simpa using G.exposed.card_le_univ
  simp only [GenIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  have hh : Fintype.card {i : Fin m // i ∉ G.exposed} = m - G.exposed.card := by
    simpa using (Finset.card_compl G.exposed)
  rw [hh]
  omega

end EML
