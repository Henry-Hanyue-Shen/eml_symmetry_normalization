import EML.Slice

namespace EML

variable {m n N : ℕ}

theorem sliceChart_contDiff (G : Graph m n) (σ : SliceSigns m) :
    ContDiff ℝ ⊤ (sliceChart G σ) := by
  have hb (i : Fin m) : ContDiff ℝ ⊤ (fun p : SliceCoords G => p.1 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hh (i : {i // i ∉ G.exposed}) (r : Fin 2) :
      ContDiff ℝ ⊤ (fun p : SliceCoords G => p.2.1 i r) :=
    (contDiff_apply_apply ℝ ℝ i r).comp (contDiff_fst.comp contDiff_snd)
  have ho (i : G.exposed) (r : Fin 4) :
      ContDiff ℝ ⊤ (fun p : SliceCoords G => p.2.2 i r) :=
    (contDiff_apply_apply ℝ ℝ i r).comp (contDiff_snd.comp contDiff_snd)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro q
  by_cases hi : i ∈ G.exposed
  · fin_cases q <;> simp only [sliceChart,hi,dif_pos, dif_neg,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_four,vec6_last]
    · exact ho ⟨i,hi⟩ 0
    · exact hb i
    · exact contDiff_const
    · exact ho ⟨i,hi⟩ 1
    · exact ho ⟨i,hi⟩ 2
    · exact ho ⟨i,hi⟩ 3
  · fin_cases q <;> simp only [sliceChart,hi,dif_pos, dif_neg,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_four,vec6_last]
    · exact contDiff_const.mul (circleX_contDiff.comp (hh ⟨i,hi⟩ 0))
    · exact hb i
    · exact contDiff_const
    · exact circleY_contDiff.comp (hh ⟨i,hi⟩ 0)
    · exact contDiff_const.mul (circleX_contDiff.comp (hh ⟨i,hi⟩ 1))
    · exact circleY_contDiff.comp (hh ⟨i,hi⟩ 1)

theorem sliceInverse_contDiffAt (G : Graph m n) (σ : SliceSigns m) (θ : Params m)
    (hp : sliceHemisphere G σ θ) : ContDiffAt ℝ ⊤ (sliceInverse G σ) θ := by
  have hc (i : Fin m) (q : Fin 6) : ContDiffAt ℝ ⊤ (fun η : Params m => η i q) θ :=
    (contDiff_apply_apply ℝ ℝ i q).contDiffAt
  apply ContDiffAt.prod
  · exact contDiffAt_pi.mpr fun i => hc i b
  · apply ContDiffAt.prod
    · apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro r
      fin_cases r
      · exact (hc i.val d).div (contDiffAt_const.add (contDiffAt_const.mul (hc i.val a)))
          (hp i.val i.property).1.ne'
      · exact (hc i.val f).div (contDiffAt_const.add (contDiffAt_const.mul (hc i.val e)))
          (hp i.val i.property).2.ne'
    · apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro r
      fin_cases r
      · exact hc i.val a
      · exact hc i.val d
      · exact hc i.val e
      · exact hc i.val f

theorem sliceHemisphere_isOpen (G : Graph m n) (σ : SliceSigns m) :
    IsOpen {θ : Params m | sliceHemisphere G σ θ} := by
  simp only [sliceHemisphere,Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  by_cases hi : i ∈ G.exposed
  · simp [hi]
  · simp only [hi,not_false_eq_true,true_implies,Set.setOf_and]
    apply isOpen_iInter_of_finite
    intro _
    apply IsOpen.inter
    · exact isOpen_lt continuous_const
        (continuous_const.add (continuous_const.mul ((contDiff_apply_apply ℝ ℝ (n := ⊤) i a).continuous)))
    · exact isOpen_lt continuous_const
        (continuous_const.add (continuous_const.mul ((contDiff_apply_apply ℝ ℝ (n := ⊤) i e).continuous)))

/-- Explicit local smooth coordinates for the normalized set inside its positive-log domain.
The parameter space has finrank 3m+2o. The construction proves both inverse identities and the exact local image. -/
structure SmoothSliceChart (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m) where
  param : SliceCoords G
  toFun : SliceCoords G → Params m
  invFun : Params m → SliceCoords G
  source : Set (SliceCoords G)
  target : Set (Params m)
  source_open : IsOpen source
  target_open : IsOpen target
  param_mem : param ∈ source
  center_mem : θ ∈ target
  map_center : toFun param = θ
  smooth : ContDiffOn ℝ ⊤ toFun source
  inverse_smooth : ContDiffOn ℝ ⊤ invFun target
  left_inv : ∀ p ∈ source, invFun (toFun p) = p
  right_inv : ∀ η ∈ target, normalized G η → toFun (invFun η) = η
  image_eq : toFun '' source = {η | η ∈ target ∧ normalized G η}
  target_domain : ∀ η ∈ target, positiveDomain G data η

/-- A complete local-chart proof of the smooth-slice assertion at every normalized point. -/
noncomputable def smoothSliceChart (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) (hp : positiveDomain G data θ) (hn : normalized G θ) :
    SmoothSliceChart G data θ := by
  let σ := signsAt θ
  have hs : validSigns σ := signsAt_valid θ
  have hhem : sliceHemisphere G σ θ := signsAt_hemisphere G θ
  have hright := sliceChart_inverse G σ hs θ hn hhem
  let V : Set (SliceCoords G) := {p | positiveDomain G data (sliceChart G σ p)}
  let W : Set (Params m) := {η | positiveDomain G data η ∧ sliceHemisphere G σ η}
  refine {
    param := sliceInverse G σ θ
    toFun := sliceChart G σ
    invFun := sliceInverse G σ
    source := V
    target := W
    source_open := ?_
    target_open := ?_
    param_mem := ?_
    center_mem := ⟨hp,hhem⟩
    map_center := hright
    smooth := (sliceChart_contDiff G σ).contDiffOn
    inverse_smooth := ?_
    left_inv := ?_
    right_inv := ?_
    image_eq := ?_
    target_domain := ?_ }
  · exact (positiveDomain_isOpen G data).preimage (sliceChart_contDiff G σ).continuous
  · exact (positiveDomain_isOpen G data).inter (sliceHemisphere_isOpen G σ)
  · change positiveDomain G data (sliceChart G σ (sliceInverse G σ θ))
    rw [hright]
    exact hp
  · intro η hη
    exact (sliceInverse_contDiffAt G σ η hη.2).contDiffWithinAt
  · intro p hp
    exact sliceInverse_chart G σ hs p
  · intro η hη hnorm
    exact sliceChart_inverse G σ hs η hnorm hη.2
  · ext η
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨hp,sliceChart_hemisphere G σ hs p⟩,sliceChart_normalized G σ hs p⟩
    · rintro ⟨hη,hnorm⟩
      have he := sliceChart_inverse G σ hs η hnorm hη.2
      refine ⟨sliceInverse G σ η,?_,he⟩
      change positiveDomain G data (sliceChart G σ (sliceInverse G σ η))
      rw [he]
      exact hη.1
  · intro η hη
    exact hη.1

theorem normalized_smooth_slice {m n N : ℕ} (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) (hp : positiveDomain G data θ) (hn : normalized G θ) :
    Nonempty (SmoothSliceChart G data θ) ∧ Module.finrank ℝ (SliceCoords G) = 3*m+2*G.exposed.card :=
  ⟨⟨smoothSliceChart G data θ hp hn⟩,sliceCoords_finrank G⟩

end EML
