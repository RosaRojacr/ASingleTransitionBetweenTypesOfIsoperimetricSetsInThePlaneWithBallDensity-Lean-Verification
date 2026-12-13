import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C120 : @BallDensity.CchordAbscissa = @referenceC120 := rfl
#print axioms C120

end ContractCheck
end BallDensity
end
