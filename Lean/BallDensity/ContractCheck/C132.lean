import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C132 : ∀ l : ℝ, densityParam l → areaC l 0 = 0 ∧ perimC l 0 = 0 ∧ Tendsto (areaC l) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ Tendsto (perimC l) (𝓝[>] (0 : ℝ)) (𝓝 0) := @BallDensity.C_zero_analytic
#print axioms C132

end ContractCheck
end BallDensity
end
