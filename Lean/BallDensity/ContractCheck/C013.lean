import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C013 : ∀ l : ℝ, densityParam l → 0 < angleA l ∧ angleA l < Real.pi/2 ∧ Real.cos (angleA l) = l ∧ Real.sin (angleA l) = sineA l ∧ 0 < sineA l ∧ sineA l < 1 := @BallDensity.angle_constants
#print axioms C013

end ContractCheck
end BallDensity
end
