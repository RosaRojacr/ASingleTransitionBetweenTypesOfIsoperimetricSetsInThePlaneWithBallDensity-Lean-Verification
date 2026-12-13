import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C077 : ∀ t : ℝ, seg (Real.pi - t) = Real.pi - seg t := @BallDensity.seg_supp
#print axioms C077

end ContractCheck
end BallDensity
end
