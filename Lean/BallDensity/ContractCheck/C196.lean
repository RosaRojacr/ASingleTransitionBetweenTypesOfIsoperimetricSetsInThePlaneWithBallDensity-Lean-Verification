import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C196 : @BallDensity.transitionPerim = @referenceC196 := rfl
#print axioms C196

end ContractCheck
end BallDensity
end
