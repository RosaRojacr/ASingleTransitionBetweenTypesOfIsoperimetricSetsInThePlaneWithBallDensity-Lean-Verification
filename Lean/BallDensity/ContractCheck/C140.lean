import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C140 : ∀ (l R : ℝ), densityParam l → 0 < R → HasDerivAt (beta l) (-(sineA l) / discr l R) R ∧ HasDerivAt angleC (-1 / (1 + R ^ 2)) R := @BallDensity.angle_derivatives
#print axioms C140

end ContractCheck
end BallDensity
end
