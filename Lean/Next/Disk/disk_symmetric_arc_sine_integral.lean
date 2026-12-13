import Next.Disk.disk_sine_quotient_tendsto

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The odd normal component integrates to zero on every symmetric circle arc. -/
theorem disk_symmetric_arc_sine_integral (r : ℝ) :
    (∫ t in (-r)..r, Real.sin t) = 0 := by
  rw [integral_sin, Real.cos_neg]
  ring

end BallDensity
end
