import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C181 : ∀ l : ℝ, densityParam l → (∀ p : ℝ, p0 l ≤ p → perimB l (rB l p) = p ∧ perimC l (rC l p) = p) ∧ (∀ R : ℝ, 0 ≤ R → rB l (perimB l R) = R ∧ rC l (perimC l R) = R) ∧ rB l (p0 l) = 0 ∧ 0 < rC l (p0 l) ∧ (∀ p : ℝ, p0 l < p → 0 < rB l p ∧ 0 < rC l p) := @BallDensity.perim_inverse_eq
#print axioms C181

end ContractCheck
end BallDensity
end
