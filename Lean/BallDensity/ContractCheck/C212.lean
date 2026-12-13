import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C212 : IsOpen {z | U z} ∧ IsOpen {z | Upos z} := @BallDensity.smooth_domains_open
#print axioms C212

end ContractCheck
end BallDensity
end
