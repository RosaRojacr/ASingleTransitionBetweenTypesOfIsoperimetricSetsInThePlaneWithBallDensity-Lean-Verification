import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C080 : seg Real.pi = Real.pi := @BallDensity.seg_pi
#print axioms C080

end ContractCheck
end BallDensity
end
