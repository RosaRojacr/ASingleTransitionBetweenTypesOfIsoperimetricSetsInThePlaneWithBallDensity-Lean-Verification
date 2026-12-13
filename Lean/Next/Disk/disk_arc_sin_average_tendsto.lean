import Next.Disk.disk_arc_cos_average_tendsto

noncomputable section
namespace BallDensity
open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The normalized tangential component of the same symmetric arc average is zero. -/
theorem disk_arc_sin_average_tendsto :
    Tendsto
      (fun r : ℝ => (1 / (2 * r)) * ∫ t in (-r)..r, Real.sin t)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hEq :
      (fun r : ℝ => (1 / (2 * r)) * ∫ t in (-r)..r, Real.sin t) =
        fun _ : ℝ => 0 := by
    funext r
    rw [disk_symmetric_arc_sine_integral]
    simp
  rw [hEq]
  exact tendsto_const_nhds

end BallDensity
end
