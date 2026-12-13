import Next.Inverse.areaB_radius_partial_invertible

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem areaC_radius_partial_invertible (l v R : ℝ)
    (hl : densityParam l) (hR : 0 < R) :
    ((fderiv ℝ
      (fun w : (ℝ × ℝ) × ℝ => areaC w.1.1 w.2 - w.1.2) ((l, v), R)) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun w => areaC w.1.1 w.2 - w.1.2
  let u : (ℝ × ℝ) × ℝ := ((l, v), R)
  let H : ℝ →L[ℝ] ℝ := fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have hz : Upos (l, R) := ⟨hl, hR⟩
  have hareaWithin := (ContractCheck.C213 areaC (by simp)) (l, R) hz
  have harea : ContDiffAt ℝ ∞ (Function.uncurry areaC) (l, R) :=
    hareaWithin.contDiffAt ((ContractCheck.C212).2.mem_nhds hz)
  have hproj : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) u := by
    fun_prop
  have hfarea : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => areaC w.1.1 w.2) u := by
    simpa [Function.comp_def] using harea.comp u hproj
  have hvalue : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => w.1.2) u := by
    fun_prop
  have hf : ContDiffAt ℝ ∞ f u := by
    change ContDiffAt ℝ ∞
      (fun w : (ℝ × ℝ) × ℝ => areaC w.1.1 w.2 - w.1.2) u
    exact hfarea.sub hvalue
  have hF := (hf.differentiableAt (by simp)).hasFDerivAt
  have hcomp := hF.comp R
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)
      (l, v) R)
  let d := deriv (fun r : ℝ => areaC l r - v) R
  have hdpos : 0 < d := (area_equation_radius_deriv_pos l v R hl hR).2
  have hHone : H 1 = d := by
    have hder := hcomp.hasDerivAt.deriv
    change d = H 1 at hder
    exact hder.symm
  have hH : H = d • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simpa using hHone
  change H.IsInvertible
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · ext
    simp [hH, hdpos.ne']
  · ext
    simp [hH, hdpos.ne']

end BallDensity
end
