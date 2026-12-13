import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C123 : @BallDensity.CpieceUnit = @referenceC123 := rfl
#print axioms C123

end ContractCheck
end BallDensity
end
