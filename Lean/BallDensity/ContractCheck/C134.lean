import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C134 : targetC134 := @BallDensity.cmv_B_formula_change
#print axioms C134

end ContractCheck
end BallDensity
end
