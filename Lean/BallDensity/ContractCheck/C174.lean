import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C174 : ∀ (l R : ℝ), densityParam l → 0 < R → l < R → gapX l R = phi (R - l) (sineA l) ∧ gapX l R < sineA l ∧ gapX l R < phi R 1 ∧ phi R 1 = R * angleC R := @BallDensity.X_large
#print axioms C174

end ContractCheck
end BallDensity
end
