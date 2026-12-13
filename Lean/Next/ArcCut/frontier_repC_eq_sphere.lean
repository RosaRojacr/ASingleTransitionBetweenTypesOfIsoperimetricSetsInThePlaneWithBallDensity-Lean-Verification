import Next.ArcCut.cos_ge_of_mem_signed_interval

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The open C representative has the sphere as its frontier. -/
theorem frontier_repC_eq_sphere (R : ℝ) (hR : 0 < R) :
    frontier (repC R) = Metric.sphere (centerC R) R := by
  rw [repC, frontier_ball (centerC R) hR.ne']

end BallDensity
end
