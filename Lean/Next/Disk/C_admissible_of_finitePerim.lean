import Next.Disk.C_disk_volume_finite

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The C representative is null-measurable; finite perimeter remains a separate premise. -/
theorem C_admissible_of_finitePerim (R : ℝ) (hR : 0 < R)
    (hP : FinitePerim (Metric.ball (centerC R) R)) :
    admissible (Metric.ball (centerC R) R) := by
  rcases hP with ⟨_, hgradient⟩
  exact ⟨⟨disk_nullMeasurable (centerC R) R, hgradient⟩,
    C_disk_volume_finite R hR⟩

#print axioms disk_symmetric_arc_sine_integral
#print axioms disk_symmetric_arc_cos_integral
#print axioms disk_arc_cos_average_tendsto
#print axioms disk_arc_sin_average_tendsto
#print axioms disk_sine_quotient_tendsto
#print axioms disk_nullMeasurable
#print axioms C_disk_volume
#print axioms C_disk_volume_finite
#print axioms C_admissible_of_finitePerim

#print axioms disk_volume
#print axioms disk_volume_finite
#check BallDensity.ContractCheck.targetC068
#check BallDensity.ContractCheck.targetC070

end BallDensity

end
