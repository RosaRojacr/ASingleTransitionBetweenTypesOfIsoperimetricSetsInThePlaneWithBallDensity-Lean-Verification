import Next.Disk.disk_arc_sin_average_tendsto

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Planar Lebesgue area of an open Euclidean disk. -/
theorem disk_volume (c : Plane) (R : ℝ) (hR : 0 < R) :
    (volume : Measure Plane) (Metric.ball c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two]
  rw [← ENNReal.ofReal_pow (le_of_lt hR) 2]
  rw [ENNReal.ofReal_mul' (sq_nonneg R)]
  ac_rfl

end BallDensity
end
