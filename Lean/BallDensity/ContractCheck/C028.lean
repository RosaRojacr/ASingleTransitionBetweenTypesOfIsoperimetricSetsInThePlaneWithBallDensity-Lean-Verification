import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C028 : ∀ (l : ℝ), (0 < l ∧ l < 1) → ∀ x : Plane, l ≤ planeDensity l x ∧ planeDensity l x ≤ 1 := @BallDensity.density_bounds
#print axioms C028

end ContractCheck
end BallDensity
end
