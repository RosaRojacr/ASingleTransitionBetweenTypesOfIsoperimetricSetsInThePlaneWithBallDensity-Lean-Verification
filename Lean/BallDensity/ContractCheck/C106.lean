import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C106 : ∀ l : ℝ, densityParam l → beta l 0 = Real.pi - angleA l ∧ (∀ R : ℝ, 0 ≤ R → beta l R = Real.pi / 2 - Real.arctan ((R - l) / sineA l) ∧ beta l R ∈ Set.Ioc 0 (Real.pi - angleA l) ∧ beta l R < Real.pi ∧ Real.cos (beta l R) / Real.sin (beta l R) = (R - l) / sineA l ∧ radiusOfBeta l (beta l R) = R) ∧ (∀ t ∈ Set.Ioc 0 (Real.pi - angleA l), beta l (radiusOfBeta l t) = t) := @BallDensity.beta_inverse
#print axioms C106

end ContractCheck
end BallDensity
end
