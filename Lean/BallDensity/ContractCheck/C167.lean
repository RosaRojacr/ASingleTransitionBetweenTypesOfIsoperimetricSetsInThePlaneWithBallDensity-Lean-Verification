import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C167 : ∀ (x y : ℝ), 0 < x → 0 < y → phi x y = ∫ u in (0 : ℝ)..y, x ^ 2 / (x ^ 2 + u ^ 2) := @BallDensity.phi_integral
#print axioms C167

end ContractCheck
end BallDensity
end
