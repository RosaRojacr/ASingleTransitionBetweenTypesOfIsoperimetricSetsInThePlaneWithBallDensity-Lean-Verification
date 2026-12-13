import Paper.Scope.explicitPersistence
import Paper.SlopeAtStar.priceAtStar

noncomputable section
namespace BallDensity.Paper
open Set Filter
open scoped ContDiff Topology

/-- The explicit crossing area varies smoothly with the density parameter. -/
theorem areaSmooth : ContractCheck.targetC218 := by
  change ContDiffOn ℝ ∞ transitionArea (Ioo 0 1)
  apply isOpen_Ioo.contDiffOn_iff.mpr
  intro l hl
  have hparam : densityParam l := hl
  let z : ℝ × ℝ := (l, transitionArea l)
  let f : ℝ × ℝ → ℝ := fun w => B w.1 w.2 - C w.1 w.2
  have hv := (scalar_crossing l hparam).1
  have hz : U z := ⟨hparam, hv⟩
  have hzero : f z = 0 := sub_eq_zero.mpr ((scalar_order l _ hparam hv).2.1.mpr rfl)
  obtain ⟨hB, hC⟩ := perimeter_at_area_inverse_joint_smooth
  have hsubset : {w | U w} ⊆ {w | Upos w} := fun _ hw =>
    ⟨hw.1, (mul_pos hw.1.1 Real.pi_pos).trans hw.2⟩
  have hdom : {w | U w} ∈ 𝓝 z := ContractCheck.C212.1.mem_nhds hz
  have hf : ContDiffAt ℝ ∞ f z := ((hB.sub (hC.mono hsubset)) z hz).contDiffAt hdom

  -- The right partial is multiplication by the nonzero scalar from transversality.
  let H : ℝ →L[ℝ] ℝ := fderiv ℝ f z ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  let d := deriv (fun v => B l v - C l v) (transitionArea l)
  have hd : 0 < d := (transverse l hparam).2
  have hF := (hf.differentiableAt (by simp)).hasFDerivAt
  have hpartial := hF.comp (transitionArea l)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (E := ℝ) (F := ℝ) l (transitionArea l))
  have hHone : H 1 = d := hpartial.hasDerivAt.deriv.symm
  have hH : H = d • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simpa using hHone
  have hinv : H.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · ext
      simp [hH, hd.ne']
    · ext
      simp [hH, hd.ne']

  let g := ContDiffAt.implicitFunction hf (by norm_num) hinv
  have hg : ContDiffAt ℝ ∞ g l := ContDiffAt.contDiffAt_implicitFunction hf (by norm_num) hinv
  have hgself : g l = transitionArea l :=
    ContDiffAt.implicitFunction_apply_self hf (by norm_num) hinv
  have hsolve : ∀ᶠ m in 𝓝 l, f (m, g m) = f z :=
    ContDiffAt.eventually_apply_implicitFunction hf (by norm_num) hinv
  have hgraph : ContinuousAt (fun m => (m, g m)) l := continuousAt_id.prodMk hg.continuousAt
  have hnear : ∀ᶠ m in 𝓝 l, U (m, g m) := by
    refine ContinuousAt.preimage_mem_nhds (t := {w | U w}) hgraph ?_
    rwa [hgself]
  have heq : transitionArea =ᶠ[𝓝 l] g := by
    filter_upwards [hnear, hsolve] with m hm hroot
    have he : B m (g m) = C m (g m) := sub_eq_zero.mp (hroot.trans hzero)
    exact ((scalar_order m (g m) hm.1 hm.2).2.1.mp he).symm
  exact ContDiffAt.congr_of_eventuallyEq hg heq

#print axioms areaSmooth
end BallDensity.Paper

end
