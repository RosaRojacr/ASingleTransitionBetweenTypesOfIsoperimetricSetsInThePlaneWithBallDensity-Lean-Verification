import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C168 : ∀ (x y : ℝ), 0 < x → 0 < y → phi x y < y := @BallDensity.phi_lt_y
#print axioms C168

end ContractCheck
end BallDensity
end
