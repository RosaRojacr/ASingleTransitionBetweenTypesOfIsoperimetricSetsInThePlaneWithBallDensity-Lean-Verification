import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C157 : ∀ l : ℝ, densityParam l → (∀ v : ℝ, l*Real.pi ≤ v → 0 ≤ RB l v ∧ areaB l (RB l v) = v) ∧ (∀ v : ℝ, 0 ≤ v → 0 ≤ RC l v ∧ areaC l (RC l v) = v) ∧ (∀ R : ℝ, 0 ≤ R → RB l (areaB l R) = R ∧ RC l (areaC l R) = R) ∧ RB l (l*Real.pi) = 0 ∧ (∀ v : ℝ, l*Real.pi < v → 0 < RB l v) ∧ (∀ v : ℝ, 0 < v → 0 < RC l v) := @BallDensity.profile_area_inverses
#print axioms C157

end ContractCheck
end BallDensity
end
