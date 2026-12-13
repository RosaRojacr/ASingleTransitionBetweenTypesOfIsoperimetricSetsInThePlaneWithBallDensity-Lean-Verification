import Next.Disk.disk_volume

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Open disks have finite planar measure, the volume conjunct needed for admissibility. -/
theorem disk_volume_finite (c : Plane) (R : ℝ) (hR : 0 < R) :
    (volume : Measure Plane) (Metric.ball c R) < ⊤ := by
  rw [disk_volume c R hR]
  exact ENNReal.ofReal_lt_top

end BallDensity
end
