import EML.UpstreamIFT
import EML.Rank
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped Topology
open Filter

namespace EML

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An local parametrized graph, with a smooth ambient linear left inverse. -/
structure LocalEmbeddingData (f : E → F) (x : E) where
  center : E
  source : Set E
  source_open : IsOpen source
  center_mem : center ∈ source
  chart : E → F
  projection : F →L[ℝ] E
  chart_center : chart center = f x
  chart_smooth : ContDiffOn ℝ ⊤ chart source
  projection_chart : ∀ p ∈ source, projection (chart p) = p
  chart_range : ∀ p ∈ source, ∃ y, chart p = f y

/-- The finite-dimensional injective-derivative theorem, proved through a left projection
and the smooth inverse function theorem. -/
noncomputable def localEmbeddingOfInjective (f : E → F) (x : E)
    (hf : ContDiff ℝ ⊤ f) (hinj : Function.Injective (fderiv ℝ f x)) : LocalEmbeddingData f x := Classical.choice (by
  classical
  let L := fderiv ℝ f x
  have hker : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨q,hq⟩ := L.toLinearMap.exists_leftInverse_of_injective hker
  let Q : F →L[ℝ] E := q.toContinuousLinearMap
  have hQL : Q.comp L = ContinuousLinearMap.id ℝ E := by
    ext v
    exact DFunLike.congr_fun hq v
  let g : E → E := fun y => Q (f y)
  have hg : ContDiff ℝ ⊤ g := Q.contDiff.comp hf
  have hfd : HasFDerivAt f L x := (hf.differentiable (by simp) x).hasFDerivAt
  have hgd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) x := by
    have hc := Q.hasFDerivAt.comp x hfd
    simpa only [hQL] using hc
  let H : PartialHomeomorph E E := hg.contDiffAt.toPartialHomeomorph g hgd (by simp)
  have hHcoe : (H : E → E) = g := rfl
  have hx : x ∈ H.source := hg.contDiffAt.mem_toPartialHomeomorph_source hgd (by simp)
  have hy : g x ∈ H.target := hg.contDiffAt.image_mem_toPartialHomeomorph_target hgd (by simp)
  have hcenter : H.symm (g x) = x := H.left_inv hx
  have hinv : ContDiffAt ℝ ⊤ H.symm (g x) := by
    apply H.contDiffAt_symm hy
    · simpa only [hHcoe,hcenter] using hgd
    · simpa only [hHcoe,hcenter] using hg.contDiffAt (x := x)
  have hnear : H.target ∩ {y | ContDiffAt ℝ ⊤ H.symm y} ∈ 𝓝 (g x) :=
    inter_mem (H.open_target.mem_nhds hy) (hinv.eventually (by simp))
  obtain ⟨U,hU,hUopen,hxU⟩ := mem_nhds_iff.mp hnear
  refine ⟨{
    center := g x
    source := U
    source_open := hUopen
    center_mem := hxU
    chart := fun y => f (H.symm y)
    projection := Q
    chart_center := congrArg f hcenter
    chart_smooth := ?_
    projection_chart := ?_
    chart_range := ?_ }⟩
  · intro y hyU
    exact (hf.contDiffAt.comp y (hU hyU).2).contDiffWithinAt
  · intro y hyU
    exact H.right_inv (hU hyU).1
  · intro y hyU
    exact ⟨H.symm y,rfl⟩)

theorem LocalEmbeddingData.injectiveOn {f : E → F} {x : E} (C : LocalEmbeddingData f x) :
    Set.InjOn C.chart C.source := by
  intro p hp q hq he
  have hh := congrArg C.projection he
  simpa only [C.projection_chart p hp,C.projection_chart q hq] using hh

end EML
