import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C108 : ∀ l : ℝ, densityParam l → (∀ R : ℝ, 0 ≤ R → R < l → Real.pi / 2 < beta l R) ∧ beta l l = Real.pi / 2 ∧ (∀ R : ℝ, l < R → beta l R = Real.arctan (sineA l / (R - l))) := @BallDensity.beta_branches
#print axioms C108

end ContractCheck
end BallDensity
end
