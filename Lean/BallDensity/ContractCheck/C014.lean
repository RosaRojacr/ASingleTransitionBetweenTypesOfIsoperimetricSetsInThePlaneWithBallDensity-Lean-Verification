import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C014 : ∀ l R : ℝ, densityParam l → discr l R = (R-l)^2 + (sineA l)^2 ∧ 0 < discr l R := @BallDensity.discriminant_positive
#print axioms C014

end ContractCheck
end BallDensity
end
