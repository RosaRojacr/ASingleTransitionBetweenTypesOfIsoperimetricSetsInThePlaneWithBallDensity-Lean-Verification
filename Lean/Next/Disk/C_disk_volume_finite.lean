import Next.Disk.C_disk_volume

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The C representative has finite planar volume independently of its perimeter proof. -/
theorem C_disk_volume_finite (R : ℝ) (hR : 0 < R) :
    (volume : Measure Plane) (Metric.ball (centerC R) R) < ⊤ :=
  disk_volume_finite (centerC R) R hR

end BallDensity
end
