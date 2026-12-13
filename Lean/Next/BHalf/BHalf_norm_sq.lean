import Next.BHalf.BHalf_Bcircle_cut_scalar

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Euclidean squared norm in the fixed two-coordinate chart. -/
theorem BHalf_norm_sq (x : Plane) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
  simpa [EuclideanSpace.norm_eq, Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs] using hs

end BallDensity
end
