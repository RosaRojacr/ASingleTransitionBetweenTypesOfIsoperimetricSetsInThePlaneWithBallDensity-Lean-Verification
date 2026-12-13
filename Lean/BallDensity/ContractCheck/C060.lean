import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C060 : ∀ (l v : ℝ) (F : Set (Set Plane)), (0 < l ∧ l < 1) → BddBelow (values l v F) := @BallDensity.valueSet_bddBelow
#print axioms C060

end ContractCheck
end BallDensity
end
