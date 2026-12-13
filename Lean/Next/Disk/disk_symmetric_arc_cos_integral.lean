import Next.Disk.disk_symmetric_arc_sine_integral

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The mean radial component on a symmetric circle arc is `sin r / r`. -/
theorem disk_symmetric_arc_cos_integral (r : ℝ) :
    (∫ t in (-r)..r, Real.cos t) = 2 * Real.sin r := by
  rw [integral_cos, Real.sin_neg]
  ring

end BallDensity
end
