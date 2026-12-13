import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C061 : ∀ (l v : ℝ) (E : Set Plane), (0 < l ∧ l < 1) → (minimizer l v E ↔ admissible E ∧ weightedArea l E = v ∧ ∀ F : Set Plane, admissible F → weightedArea l F = v → weightedPerimeter l E ≤ weightedPerimeter l F) := @BallDensity.minimizer_iff_compare
#print axioms C061

end ContractCheck
end BallDensity
end
