import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C201 : ∀ l p : ℝ, densityParam l → p0 l ≤ p → commonAreaDiff l p ≤ commonAreaDiff l (p0 l) - (l*(angleA l-sineA l)/Real.pi)*(p-p0 l) := @BallDensity.G_affine_upper
#print axioms C201

end ContractCheck
end BallDensity
end
