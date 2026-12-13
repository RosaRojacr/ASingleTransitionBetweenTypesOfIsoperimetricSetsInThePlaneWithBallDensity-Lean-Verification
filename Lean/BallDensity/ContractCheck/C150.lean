import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C150 : ∀ (l R : ℝ), densityParam l → 0 < R → Real.pi * (1 + l) * R < perimC l R ∧ perimC l R < 2 * Real.pi * R ∧ Real.pi * (1 + l) * R ^ 2 / 2 < areaC l R ∧ areaC l R < Real.pi * R ^ 2 := @BallDensity.growthC
#print axioms C150

end ContractCheck
end BallDensity
end
