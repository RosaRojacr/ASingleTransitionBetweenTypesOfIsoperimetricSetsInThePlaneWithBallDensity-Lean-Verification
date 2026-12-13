import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C149 : ∀ (l R : ℝ), densityParam l → 0 < R → 2 * l * Real.pi + 2 * seg (angleA l) * R ≤ perimB l R ∧ l * Real.pi + seg (angleA l) * R ^ 2 ≤ areaB l R := @BallDensity.growthB
#print axioms C149

end ContractCheck
end BallDensity
end
