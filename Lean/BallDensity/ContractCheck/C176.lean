import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C176 : ∀ (l R : ℝ), densityParam l → 0 < R → 2 * l * (angleA l - sineA l) < perimB l R - perimC l R ∧ 0 < 2 * l * (angleA l - sineA l) := @BallDensity.sameRadius_gap
#print axioms C176

end ContractCheck
end BallDensity
end
