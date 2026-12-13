import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C200 : ∀ l p : ℝ, densityParam l → p0 l < p → deriv (commonAreaDiff l) p < -(l*(angleA l-sineA l)/Real.pi) ∧ -(l*(angleA l-sineA l)/Real.pi) < 0 := @BallDensity.G_deriv_uniform
#print axioms C200

end ContractCheck
end BallDensity
end
