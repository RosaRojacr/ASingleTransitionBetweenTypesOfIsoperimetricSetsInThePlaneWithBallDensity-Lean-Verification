import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C092 : @BallDensity.CouterArc = @referenceC092 := rfl
#print axioms C092

end ContractCheck
end BallDensity
end
