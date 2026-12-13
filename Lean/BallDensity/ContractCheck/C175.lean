import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C175 : ∀ l : ℝ, densityParam l → sineA l = Real.sin (angleA l) ∧ sineA l < angleA l ∧ 0 < l * (angleA l - sineA l) := @BallDensity.angle_gap_pos
#print axioms C175

end ContractCheck
end BallDensity
end
