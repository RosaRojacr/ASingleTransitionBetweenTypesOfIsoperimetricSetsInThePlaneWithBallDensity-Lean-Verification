import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C135 : targetC135 := @BallDensity.cmv_C_formula_change
#print axioms C135

end ContractCheck
end BallDensity
end
