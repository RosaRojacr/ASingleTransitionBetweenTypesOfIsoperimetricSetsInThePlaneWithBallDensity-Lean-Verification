import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C143 : ∀ (l R : ℝ), densityParam l → 0 < R → deriv seg (beta l R + angleA l) - R ^ 2 * deriv seg (beta l R) = 0 ∧ deriv seg (Real.pi / 2 - angleC R) - R ^ 2 * deriv seg (angleC R) = 0 := @BallDensity.area_cancellations
#print axioms C143

end ContractCheck
end BallDensity
end
