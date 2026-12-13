import EML.OutputRank
import EML.ActionSmoothness

set_option maxHeartbeats 1000000

namespace EML

variable {m n : ℕ}

abbrev SymmetryCoords (G : Graph m n) (θ : Params m) := GenIndex G θ → ℝ

noncomputable def symmetryAction (G : Graph m n) (θ : Params m)
    (s : GenIndex G θ) (t : ℝ) (η : Params m) : Params m :=
  match s with
  | .inl i => X η i t
  | .inr (.inl i) => Y G η i.val t
  | .inr (.inr i) => Z G η i.val t

@[simp] theorem symmetryAction_zero (G : Graph m n) (θ : Params m)
    (s : GenIndex G θ) (η : Params m) : symmetryAction G θ s 0 η = η := by
  rcases s with i | (i | i) <;> simp [symmetryAction]

theorem symmetryAction_contDiff (G : Graph m n) (θ : Params m) (s : GenIndex G θ) :
    ContDiff ℝ ⊤ (fun p : Params m × ℝ => symmetryAction G θ s p.2 p.1) := by
  rcases s with i | (i | i)
  · exact contDiff_X i
  · exact contDiff_Y G i.val
  · exact contDiff_Z G i.val

theorem symmetryAction_deriv (G : Graph m n) (θ : Params m) (s : GenIndex G θ) :
    HasDerivAt (fun t => symmetryAction G θ s t θ) (generator G θ s) 0 := by
  rcases s with i | (i | i)
  · exact hasDerivAt_X θ i
  · exact hasDerivAt_Y G θ i.val
  · exact hasDerivAt_Z G θ i.val

theorem symmetryAction_semantics {N : ℕ} (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) (s : GenIndex G θ) (t : ℝ) (η : Params m)
    (hp : positiveDomain G data η) :
    positiveDomain G data (symmetryAction G θ s t η) ∧
      outputs G data (symmetryAction G θ s t η) = outputs G data η := by
  rcases s with i | (i | i)
  · exact ⟨(positiveDomain_X_iff G data η i t).mpr hp,outputsWith_X Real.log G data η i t⟩
  · exact ⟨positiveDomain_Y G data η i.val t hp,outputs_Y G data η i.val t i.property hp⟩
  · exact ⟨(positiveDomain_Z_iff G data η i.val t).mpr hp,
      outputsWith_Z Real.log G data η i.val t ((mem_hiddenActive G θ i.val).mp i.property).1⟩

noncomputable def runSymmetrys (G : Graph m n) (θ : Params m) :
    List (GenIndex G θ) → SymmetryCoords G θ → Params m → Params m
  | [], _, η => η
  | s::ss, p, η => runSymmetrys G θ ss p (symmetryAction G θ s (p s) η)

theorem runSymmetrys_contDiff (G : Graph m n) (θ : Params m) (ss : List (GenIndex G θ)) :
    ContDiff ℝ ⊤ (fun z : Params m × SymmetryCoords G θ => runSymmetrys G θ ss z.2 z.1) := by
  induction ss with
  | nil => exact contDiff_fst
  | cons s ss ih =>
    have hev : ContDiff ℝ ⊤ (fun z : Params m × SymmetryCoords G θ => z.2 s) :=
      (contDiff_apply ℝ ℝ s).comp
        (contDiff_snd : ContDiff ℝ ⊤ (fun z : Params m × SymmetryCoords G θ => z.2))
    have hpair : ContDiff ℝ ⊤ (fun z : Params m × SymmetryCoords G θ => (z.1,z.2 s)) :=
      (contDiff_fst : ContDiff ℝ ⊤ (fun z : Params m × SymmetryCoords G θ => z.1)).prod hev
    have ha0 := (symmetryAction_contDiff G θ s).comp hpair
    have ha : ContDiff ℝ ⊤ (fun z : Params m × SymmetryCoords G θ =>
        symmetryAction G θ s (z.2 s) z.1) := by
      simpa only [Function.comp_def] using ha0
    have ht := ih.comp (ha.prod (contDiff_snd : ContDiff ℝ ⊤
      (fun z : Params m × SymmetryCoords G θ => z.2)))
    simpa only [Function.comp_def,runSymmetrys] using ht

theorem runSymmetrys_zero (G : Graph m n) (θ : Params m) (ss : List (GenIndex G θ))
    (p : SymmetryCoords G θ) (η : Params m) (hz : ∀ s ∈ ss, p s=0) : runSymmetrys G θ ss p η = η := by
  induction ss generalizing η with
  | nil => rfl
  | cons s ss ih =>
    simp only [runSymmetrys,hz s (List.mem_cons_self s ss),symmetryAction_zero]
    exact ih η (fun r hr => hz r (List.mem_cons_of_mem s hr))

noncomputable def singleSymmetry (G : Graph m n) (θ : Params m) (s : GenIndex G θ) (t : ℝ) :
    SymmetryCoords G θ := fun r => if r=s then t else 0

@[simp] theorem singleSymmetry_zero (G : Graph m n) (θ : Params m) (s : GenIndex G θ) :
    singleSymmetry G θ s 0 = 0 := by funext r; simp [singleSymmetry]

theorem runSymmetrys_single (G : Graph m n) (θ : Params m) (ss : List (GenIndex G θ))
    (hnd : ss.Nodup) (s : GenIndex G θ) (hs : s ∈ ss) (t : ℝ) (η : Params m) :
    runSymmetrys G θ ss (singleSymmetry G θ s t) η = symmetryAction G θ s t η := by
  classical
  induction ss generalizing η with
  | nil => simp at hs
  | cons r ss ih =>
    have hn := List.nodup_cons.mp hnd
    by_cases hr : r=s
    · subst r
      simp only [runSymmetrys,singleSymmetry,if_pos rfl]
      apply runSymmetrys_zero
      intro r hmem
      have hne : r ≠ s := by intro he; subst r; exact hn.1 hmem
      simp [singleSymmetry,hne]
    · simp only [runSymmetrys,singleSymmetry,if_neg hr,symmetryAction_zero]
      exact ih hn.2 (by simpa [List.mem_cons,Ne.symm hr] using hs) η

theorem runSymmetrys_semantics {N : ℕ} (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) (ss : List (GenIndex G θ)) (p : SymmetryCoords G θ) (η : Params m)
    (hp : positiveDomain G data η) :
    positiveDomain G data (runSymmetrys G θ ss p η) ∧
      outputs G data (runSymmetrys G θ ss p η) = outputs G data η := by
  induction ss generalizing η with
  | nil => exact ⟨hp,rfl⟩
  | cons s ss ih =>
    have ha := symmetryAction_semantics G data θ s (p s) η hp
    have hr := ih _ ha.1
    exact ⟨hr.1,hr.2.trans ha.2⟩

noncomputable def symmetryFamily (G : Graph m n) (θ : Params m) (p : SymmetryCoords G θ) : Params m :=
  runSymmetrys G θ Finset.univ.toList p θ

@[simp] theorem symmetryFamily_zero (G : Graph m n) (θ : Params m) : symmetryFamily G θ 0 = θ :=
  runSymmetrys_zero G θ _ _ _ (by simp)

theorem symmetryFamily_contDiff (G : Graph m n) (θ : Params m) : ContDiff ℝ ⊤ (symmetryFamily G θ) :=
  (runSymmetrys_contDiff G θ _).comp (contDiff_const.prod contDiff_id)

theorem symmetryFamily_single (G : Graph m n) (θ : Params m) (s : GenIndex G θ) (t : ℝ) :
    symmetryFamily G θ (singleSymmetry G θ s t) = symmetryAction G θ s t θ := by
  classical
  exact runSymmetrys_single G θ _ (Finset.nodup_toList _) s (by simp) t θ

theorem singleSymmetry_hasDerivAt (G : Graph m n) (θ : Params m) (s : GenIndex G θ) :
    HasDerivAt (singleSymmetry G θ s) (singleSymmetry G θ s 1) 0 := by
  classical
  apply hasDerivAt_pi.mpr
  intro r
  by_cases hr : r=s
  · simpa [singleSymmetry,hr] using hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)
  · simpa [singleSymmetry,hr] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem symmetryFamily_fderiv_single (G : Graph m n) (θ : Params m) (s : GenIndex G θ) :
    fderiv ℝ (symmetryFamily G θ) 0 (singleSymmetry G θ s 1) = generator G θ s := by
  have hf : Differentiable ℝ (symmetryFamily G θ) := (symmetryFamily_contDiff G θ).differentiable (by simp)
  have hfd : HasFDerivAt (symmetryFamily G θ) (fderiv ℝ (symmetryFamily G θ) 0)
      (singleSymmetry G θ s 0) := by simpa using (hf (0 : SymmetryCoords G θ)).hasFDerivAt
  have ha := hfd.comp_hasDerivAt 0 (singleSymmetry_hasDerivAt G θ s)
  have hb : HasDerivAt (fun t => symmetryFamily G θ (singleSymmetry G θ s t)) (generator G θ s) 0 := by
    simpa only [symmetryFamily_single] using symmetryAction_deriv G θ s
  exact ha.unique hb

theorem symmetryFamily_deriv_injective (G : Graph m n) (θ : Params m)
    (hlog : ∀ i, θ i e ≠ 0 ∨ θ i f ≠ 0) : Function.Injective (fderiv ℝ (symmetryFamily G θ) 0) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  have hrepr : ∑ s, w s • singleSymmetry G θ s 1 = w := by
    funext r
    simp [singleSymmetry,Finset.sum_apply,eq_comm]
  have hzero : ∑ s, w s • generator G θ s = 0 := by
    calc
      ∑ s, w s • generator G θ s = fderiv ℝ (symmetryFamily G θ) 0
          (∑ s, w s • singleSymmetry G θ s 1) := by
        simp only [map_sum,map_smul,symmetryFamily_fderiv_single]
      _ = fderiv ℝ (symmetryFamily G θ) 0 w := congrArg _ hrepr
      _ = 0 := hw
  have hh := Fintype.linearIndependent_iff.mp (generator_linearIndependent G θ hlog) w hzero
  funext s
  exact hh s

end EML
