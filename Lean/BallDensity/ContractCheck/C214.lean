import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C214 : ∀ l R : ℝ, densityParam l → 0 < R → 0 < deriv (areaB l) R ∧ 0 < deriv (areaC l) R := @BallDensity.radius_partial_pos
#print axioms C214

end ContractCheck
end BallDensity
end
