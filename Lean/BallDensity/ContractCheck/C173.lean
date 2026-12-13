import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C173 : ∀ (l R : ℝ), densityParam l → 0 < R → R ≤ l → gapX l R ≤ 0 ∧ 0 < sineA l ∧ gapX l R < sineA l ∧ 0 < R * angleC R ∧ gapX l R < R * angleC R := @BallDensity.X_small
#print axioms C173

end ContractCheck
end BallDensity
end
