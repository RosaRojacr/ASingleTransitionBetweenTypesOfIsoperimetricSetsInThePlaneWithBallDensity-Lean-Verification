import Next.Disk.disk_symmetric_arc_cos_integral

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The normalized radial component of a symmetric circle-arc average tends to one. -/
theorem disk_arc_cos_average_tendsto :
    Tendsto
      (fun r : ℝ => (1 / (2 * r)) * ∫ t in (-r)..r, Real.cos t)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hEq :
      (fun r : ℝ => (1 / (2 * r)) * ∫ t in (-r)..r, Real.cos t) =
        (fun r : ℝ => Real.sin r / r) := by
    funext r
    rw [disk_symmetric_arc_cos_integral]
    by_cases hr : r = 0
    · simp [hr]
    · field_simp [hr]
  rw [hEq]
  exact disk_sine_quotient_tendsto

end BallDensity
end
