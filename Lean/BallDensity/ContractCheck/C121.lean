import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C121 : @BallDensity.BpieceUnit = @referenceC121 := rfl
#print axioms C121

end ContractCheck
end BallDensity
end
