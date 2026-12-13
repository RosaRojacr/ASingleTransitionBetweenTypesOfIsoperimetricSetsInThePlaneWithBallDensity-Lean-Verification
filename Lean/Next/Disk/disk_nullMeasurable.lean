import Next.Disk.disk_volume_finite

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Every open disk is null-measurable for planar Lebesgue measure. -/
theorem disk_nullMeasurable (c : Plane) (R : ℝ) :
    NullMeasurableSet (Metric.ball c R) (volume : Measure Plane) :=
  Metric.isOpen_ball.nullMeasurableSet

end BallDensity
end
