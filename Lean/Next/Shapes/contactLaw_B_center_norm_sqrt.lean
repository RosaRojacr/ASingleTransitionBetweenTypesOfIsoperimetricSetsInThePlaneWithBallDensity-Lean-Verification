import Next.Shapes.contactLaw_center_distance

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The B contact equation selects the positive discriminant square root. -/
theorem contactLaw_B_center_norm_sqrt
    (c : Plane) (l R : ℝ) (hl : densityParam l)
    (hLaw : contactLaw c R l) :
    ‖c‖ = Real.sqrt (discr l R) := by
  have hdisc := discriminant_positive l R hl
  have hdist := contactLaw_center_distance c R l hLaw
  have hsq : ‖c‖ ^ 2 = discr l R := by
    unfold discr
    nlinarith [hdist]
  have hroot : Real.sqrt (discr l R) ^ 2 = discr l R :=
    Real.sq_sqrt (le_of_lt hdisc.2)
  have hc : 0 ≤ ‖c‖ := norm_nonneg c
  have hr : 0 ≤ Real.sqrt (discr l R) := Real.sqrt_nonneg _
  nlinarith

end BallDensity
end
