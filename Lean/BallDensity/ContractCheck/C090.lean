import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C090 : @BallDensity.BinnerArc = @referenceC090 := rfl
#print axioms C090

end ContractCheck
end BallDensity
end
