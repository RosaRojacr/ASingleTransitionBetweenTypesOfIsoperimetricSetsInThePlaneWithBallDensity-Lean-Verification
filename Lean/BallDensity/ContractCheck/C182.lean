import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C182 : targetC182 := @BallDensity.perimeter_inverse_regular
#print axioms C182

end ContractCheck
end BallDensity
end
