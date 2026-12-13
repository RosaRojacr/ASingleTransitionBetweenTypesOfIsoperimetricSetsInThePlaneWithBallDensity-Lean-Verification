import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C183 : ∀ l p : ℝ, densityParam l → p0 l < p → rB l p < rC l p := @BallDensity.radius_order
#print axioms C183

end ContractCheck
end BallDensity
end
