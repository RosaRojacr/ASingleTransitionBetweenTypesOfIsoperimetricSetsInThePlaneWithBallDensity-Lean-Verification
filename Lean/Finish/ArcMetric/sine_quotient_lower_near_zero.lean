import Mathlib
import Finish.ArcMeasure.circlePoint_dist_bounds
import Next.Disk.C_admissible_of_finitePerim

noncomputable section
namespace BallDensity.Finish

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- A punctured-neighborhood consequence of the checked sine quotient limit. -/
theorem sine_quotient_lower_near_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → 1 - ε < Real.sin x / x := by
  have hlim := BallDensity.disk_sine_quotient_tendsto
  have hevent : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), 1 - ε < Real.sin x / x :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  have hmem : {x : ℝ | 1 - ε < Real.sin x / x} ∈ 𝓝[≠] (0 : ℝ) := hevent
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem with ⟨u, hu, hsub⟩
  rcases Metric.mem_nhds_iff.mp hu with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, ?_⟩
  intro x hx0 hxδ
  apply hsub
  refine ⟨hball ?_, hx0.ne'⟩
  simpa [Real.dist_eq, abs_of_pos hx0] using hxδ

end BallDensity.Finish
end
