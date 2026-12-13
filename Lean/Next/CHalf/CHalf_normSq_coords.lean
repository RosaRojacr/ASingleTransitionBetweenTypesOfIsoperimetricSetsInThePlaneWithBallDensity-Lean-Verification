import Next.CHalf.CHalf_signedTrigArc_iff

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem CHalf_normSq_coords (P : Plane) :
    ‖P‖ ^ 2 = (P 0) ^ 2 + (P 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ]

end BallDensity
end
