import Next.Disk.disk_nullMeasurable

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The C representative's exact planar volume. -/
theorem C_disk_volume (R : ℝ) (hR : 0 < R) :
    (volume : Measure Plane) (Metric.ball (centerC R) R) =
      ENNReal.ofReal (Real.pi * R ^ 2) :=
  disk_volume (centerC R) R hR

end BallDensity
end
