import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C105 : ∀ l : ℝ, densityParam l → StrictAntiOn (radiusOfBeta l) (Set.Ioc 0 (Real.pi - angleA l)) ∧ Set.BijOn (radiusOfBeta l) (Set.Ioc 0 (Real.pi - angleA l)) (Set.Ici 0) ∧ radiusOfBeta l (Real.pi - angleA l) = 0 ∧ Tendsto (radiusOfBeta l) (𝓝[>] 0) atTop ∧ ∀ t ∈ Set.Ioc 0 (Real.pi - angleA l), HasDerivAt (radiusOfBeta l) (-(sineA l) / (Real.sin t) ^ 2) t ∧ -(sineA l) / (Real.sin t) ^ 2 < 0 := @BallDensity.beta_radius_antiEquiv
#print axioms C105

end ContractCheck
end BallDensity
end
