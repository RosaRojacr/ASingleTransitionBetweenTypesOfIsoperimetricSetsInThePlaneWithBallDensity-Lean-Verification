import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C172 : ∀ (l R : ℝ), densityParam l → 0 < R → (perimB l R - perimC l R) / 2 = l * angleA l + (1 - l) * R * angleC R - gapX l R ∧ l * angleA l + (1 - l) * R * angleC R - gapX l R = l * (angleA l - gapX l R) + (1 - l) * (R * angleC R - gapX l R) := @BallDensity.halfGap
#print axioms C172

end ContractCheck
end BallDensity
end
