import SymmetrySemantics

namespace KAEML.OffsetStructure
open EML
variable {m n : ℕ}

def ZeroOffsets (ζ : Params m) : Prop := ∀ i, ζ i f=0

def ExternalZero (G : Graph m n) (ζ : Params m) : Prop :=
  ∀ i v, G.right i=.inl v → ζ i f=0
def ExposedZero (G : Graph m n) (ζ : Params m) : Prop :=
  ∀ i j, G.right i=.inr j → j ∈ G.exposed → ζ i f=0
def SharedMinors (G : Graph m n) (ζ : Params m) : Prop :=
  ∀ i k j, G.right i=.inr j → G.right k=.inr j →
    ζ k e*ζ i f-ζ i e*ζ k f=0
def Compatible (G : Graph m n) (ζ : Params m) : Prop :=
  ExternalZero G ζ ∧ ExposedZero G ζ ∧ SharedMinors G ζ

theorem zero_act_equations (G : Graph m n) (ζ : Params m) (g : Symmetry m) :
    ZeroOffsets (act G g ζ) ↔
      ∀ i, ζ i f=ζ i e*pick (G.right i) (fun j => ζ j d*g j 1) := by
  unfold ZeroOffsets
  apply forall_congr'; intro i
  rw [act_f,mul_eq_zero]
  simp [Real.exp_ne_zero,sub_eq_zero]

/-- No coefficient division, symmetry bound, regularity or admissibility is needed. -/
theorem shared_minor_of_zero_act (G : Graph m n) (ζ : Params m) (g : Symmetry m)
    (hz : ZeroOffsets (act G g ζ)) (i k j : Fin m)
    (hi : G.right i=.inr j) (hk : G.right k=.inr j) :
    ζ k e*ζ i f-ζ i e*ζ k f=0 := by
  have hf := (zero_act_equations G ζ g).mp hz
  have hfi := hf i; have hfk := hf k
  simp only [hi,hk,pick] at hfi hfk
  rw [hfi,hfk]; ring

theorem compatible_of_zero_act (G : Graph m n) (ζ : Params m) (g : Symmetry m)
    (hg : Admissible G g) (hz : ZeroOffsets (act G g ζ)) : Compatible G ζ := by
  have hf := (zero_act_equations G ζ g).mp hz
  refine ⟨?_,?_,shared_minor_of_zero_act G ζ g hz⟩
  · intro i v hi; simpa [hi,pick] using hf i
  · intro i j hi hj
    simpa [hi,pick,(hg j hj).1] using hf i

theorem regular_preimage_symmetry (G : Graph m n) (θ ζ : Params m)
    (hl : logPairs θ) (ha : fullyActive G θ) (hn : normalize G θ=ζ) :
    ∃ g : Symmetry m, Admissible G g ∧ act G g ζ=θ := by
  rcases normalize_orbit G θ hl ha with ⟨g,hg,he⟩
  refine ⟨-g,admissible_neg G hg,?_⟩
  rw [←hn,←he,act_add,add_neg_cancel,act_zero]

theorem normalized_compatible (G : Graph m n) (θ : Params m)
    (hl : logPairs θ) (ha : fullyActive G θ) (hz : ZeroOffsets θ) :
    Compatible G (normalize G θ) := by
  rcases regular_preimage_symmetry G θ (normalize G θ) hl ha rfl with ⟨g,hg,he⟩
  apply compatible_of_zero_act G _ g hg
  rwa [he]

def HasParent (G : Graph m n) (j : Fin m) : Prop := ∃ i, G.right i=.inr j

noncomputable def anchor (G : Graph m n) (j : Fin m) : Fin m := by
  classical
  exact if h : HasParent G j then Classical.choose h else j

theorem anchor_spec (G : Graph m n) (j : Fin m) (h : HasParent G j) :
    G.right (anchor G j)=.inr j := by
  simp only [anchor,dif_pos h]
  exact Classical.choose_spec h

def AnchorCompatible (G : Graph m n) (ζ : Params m) : Prop :=
  ExternalZero G ζ ∧ ExposedZero G ζ ∧
    ∀ i j, G.right i=.inr j → j ∉ G.exposed →
      ζ (anchor G j) e*ζ i f-ζ i e*ζ (anchor G j) f=0

theorem anchor_compatible_of_compatible (G : Graph m n) (ζ : Params m)
    (hc : Compatible G ζ) : AnchorCompatible G ζ := by
  refine ⟨hc.1,hc.2.1,?_⟩
  intro i j hi _
  exact hc.2.2 i (anchor G j) j hi (anchor_spec G j ⟨i,hi⟩)

noncomputable def shift (G : Graph m n) (ζ : Params m) (j : Fin m) : ℝ := by
  classical
  exact if j ∈ G.exposed then 0
  else if HasParent G j then ζ (anchor G j) f/(ζ (anchor G j) e*ζ j d)
  else 0
noncomputable def zeroSymmetry (G : Graph m n) (ζ : Params m) : Symmetry m :=
  fun j k => if k=1 then shift G ζ j else 0

theorem zeroSymmetry_admissible (G : Graph m n) (ζ : Params m) :
    Admissible G (zeroSymmetry G ζ) := by
  intro j hj; simp [zeroSymmetry,shift,hj]

theorem zeroSymmetry_zero (G : Graph m n) (ζ : Params m)
    (hE : ∀ j, j ∉ G.exposed → HasParent G j → ζ (anchor G j) e ≠ 0)
    (hD : ∀ j, j ∉ G.exposed → HasParent G j → ζ j d ≠ 0)
    (hc : AnchorCompatible G ζ) : ZeroOffsets (act G (zeroSymmetry G ζ) ζ) := by
  apply (zero_act_equations G ζ (zeroSymmetry G ζ)).mpr
  intro i
  cases hr : G.right i with
  | inl v => simpa [hr,pick] using hc.1 i v hr
  | inr j =>
    by_cases hj : j ∈ G.exposed
    · simpa [hr,pick,zeroSymmetry,shift,hj] using hc.2.1 i j hr hj
    · have hp : HasParent G j := ⟨i,hr⟩
      have he := hE j hj hp
      have hd := hD j hj hp
      have hm := hc.2.2 i j hr hj
      have hratio : ζ j d*(ζ (anchor G j) f/(ζ (anchor G j) e*ζ j d)) =
          ζ (anchor G j) f/ζ (anchor G j) e := by
        field_simp; ring
      simp only [hr,pick,zeroSymmetry,if_pos (show (1:Fin 3)=1 from rfl),shift,if_neg hj,if_pos hp,ite_true]
      rw [hratio,←mul_div_assoc]
      apply (eq_div_iff he).mpr
      nlinarith

/-- Anchor E values and D must be nonzero. -/
theorem zero_orbit_iff_anchor (G : Graph m n) (ζ : Params m)
    (hE : ∀ j, j ∉ G.exposed → HasParent G j → ζ (anchor G j) e ≠ 0)
    (hD : ∀ j, j ∉ G.exposed → HasParent G j → ζ j d ≠ 0) :
    (∃ g : Symmetry m, Admissible G g ∧ ZeroOffsets (act G g ζ)) ↔ AnchorCompatible G ζ := by
  constructor
  · rintro ⟨g,hg,hz⟩
    exact anchor_compatible_of_compatible G ζ (compatible_of_zero_act G ζ g hg hz)
  · intro hc; exact ⟨zeroSymmetry G ζ,zeroSymmetry_admissible G ζ,zeroSymmetry_zero G ζ hE hD hc⟩

theorem zero_orbit_iff_minors (G : Graph m n) (ζ : Params m)
    (hE : ∀ j, j ∉ G.exposed → HasParent G j → ζ (anchor G j) e ≠ 0)
    (hD : ∀ j, j ∉ G.exposed → HasParent G j → ζ j d ≠ 0) :
    (∃ g : Symmetry m, Admissible G g ∧ ZeroOffsets (act G g ζ)) ↔ Compatible G ζ := by
  constructor
  · rintro ⟨g,hg,hz⟩; exact compatible_of_zero_act G ζ g hg hz
  · intro hc
    exact (zero_orbit_iff_anchor G ζ hE hD).mpr (anchor_compatible_of_compatible G ζ hc)

theorem all_parent_E_suffices (G : Graph m n) (ζ : Params m)
    (hE : ∀ i j, G.right i=.inr j → j ∉ G.exposed → ζ i e ≠ 0) :
    ∀ j, j ∉ G.exposed → HasParent G j → ζ (anchor G j) e ≠ 0 := by
  intro j hj hp; exact hE _ j (anchor_spec G j hp) hj

theorem nondegenerate_zero_orbit_iff (G : Graph m n) (ζ : Params m)
    (hE : ∀ i j, G.right i=.inr j → j ∉ G.exposed → ζ i e ≠ 0)
    (hD : ∀ j, j ∉ G.exposed → HasParent G j → ζ j d ≠ 0) :
    (∃ g : Symmetry m, Admissible G g ∧ ZeroOffsets (act G g ζ)) ↔ Compatible G ζ :=
  zero_orbit_iff_minors G ζ (all_parent_E_suffices G ζ hE) hD

theorem no_parent_shift_zero (G : Graph m n) (ζ : Params m) (j : Fin m)
    (hp : ¬HasParent G j) : shift G ζ j=0 := by
  simp [shift,hp]

theorem zero_D_requires_zero_F (G : Graph m n) (ζ : Params m) (g : Symmetry m)
    (hz : ZeroOffsets (act G g ζ)) (i j : Fin m) (hr : G.right i=.inr j)
    (hd : ζ j d=0) : ζ i f=0 := by
  simpa [hr,pick,hd] using (zero_act_equations G ζ g).mp hz i

theorem zero_E_requires_zero_F (G : Graph m n) (ζ : Params m) (g : Symmetry m)
    (hz : ZeroOffsets (act G g ζ)) (i : Fin m) (he : ζ i e=0) : ζ i f=0 := by
  simpa [he] using (zero_act_equations G ζ g).mp hz i

end KAEML.OffsetStructure
