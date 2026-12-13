import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C040 : ∀ x y : Plane, H1 (segment ℝ x y) = edist x y := @BallDensity.length_normalization
#print axioms C040

end ContractCheck
end BallDensity
end
