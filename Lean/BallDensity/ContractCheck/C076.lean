import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C076 : ∀ t : ℝ, HasDerivAt seg (2 * Real.sin t ^ 2) t := @BallDensity.seg_deriv
#print axioms C076

end ContractCheck
end BallDensity
end
