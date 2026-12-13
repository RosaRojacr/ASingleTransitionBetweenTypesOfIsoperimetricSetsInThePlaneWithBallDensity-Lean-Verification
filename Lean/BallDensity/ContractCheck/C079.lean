import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C079 : seg (Real.pi / 2) = Real.pi / 2 := @BallDensity.seg_semicircle
#print axioms C079

end ContractCheck
end BallDensity
end
