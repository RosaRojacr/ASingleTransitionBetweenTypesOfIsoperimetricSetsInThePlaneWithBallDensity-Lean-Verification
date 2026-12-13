import Next.Shapes.contactLaw_B_center_norm_sqrt

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Choose the nonnegative square-root branch for the contact center norm. -/
theorem contactLaw_zero_center_norm_sqrt
    (c : Plane) (R : ℝ) (hLaw : contactLaw c R 0) :
    ‖c‖ = Real.sqrt (1 + R ^ 2) := by
  have hsq := contactLaw_zero_center_distance c R hLaw
  have hroot : Real.sqrt (1 + R ^ 2) ^ 2 = 1 + R ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hc : 0 ≤ ‖c‖ := norm_nonneg c
  have hr : 0 ≤ Real.sqrt (1 + R ^ 2) := Real.sqrt_nonneg _
  nlinarith

end BallDensity
end
