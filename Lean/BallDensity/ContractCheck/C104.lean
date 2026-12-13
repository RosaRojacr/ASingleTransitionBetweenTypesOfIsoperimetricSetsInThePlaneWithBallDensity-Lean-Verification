import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C104 : ∀ (l t : ℝ), densityParam l → t ∈ Set.Ioc 0 (Real.pi - angleA l) → 0 < Real.sin t ∧ radiusOfBeta l t = Real.sin (t + angleA l) / Real.sin t := @BallDensity.radiusOfBeta_eq
#print axioms C104

end ContractCheck
end BallDensity
end
