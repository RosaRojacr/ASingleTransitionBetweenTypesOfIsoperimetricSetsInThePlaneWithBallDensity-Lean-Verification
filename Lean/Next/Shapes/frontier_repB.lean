import Next.Shapes.frontier_union_of_isOpen

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The B representative has precisely its two exposed circular arcs as frontier. -/
theorem frontier_repB (l R : ℝ) (hR : 0 < R) :
    frontier (repB l R) =
      (Metric.sphere 0 1 \ Metric.ball (centerB l R) R) ∪
        (Metric.sphere (centerB l R) R \ unitDisk) := by
  change frontier
      (Metric.ball (0 : Plane) 1 ∪ Metric.ball (centerB l R) R) = _
  rw [frontier_union_of_isOpen Metric.isOpen_ball Metric.isOpen_ball,
    frontier_ball 0 (by norm_num : (1 : ℝ) ≠ 0),
    frontier_ball (centerB l R) hR.ne']
  simp [unitDisk]

end BallDensity
end
