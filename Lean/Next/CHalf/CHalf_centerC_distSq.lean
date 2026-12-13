import Next.CHalf.CHalf_normSq_coords

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem CHalf_centerC_distSq (R : ℝ) (P : Plane) :
    ‖P - centerC R‖ ^ 2 =
      (P 0 - Real.sqrt (1 + R ^ 2)) ^ 2 + (P 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [centerC, e1, Fin.sum_univ_succ]

end BallDensity
end
