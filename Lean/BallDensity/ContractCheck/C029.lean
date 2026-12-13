import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C029 : ∀ (l : ℝ) (x : Plane), ‖x‖ = 1 → planeDensity l x = l := @BallDensity.density_interface
#print axioms C029

end ContractCheck
end BallDensity
end
