import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C081 : StrictMonoOn seg (Set.Icc 0 Real.pi) := @BallDensity.seg_strictMono
#print axioms C081

end ContractCheck
end BallDensity
end
