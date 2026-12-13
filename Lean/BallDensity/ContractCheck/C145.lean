import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C145 : ∀ (l R : ℝ), densityParam l → 0 < R → HasDerivAt (perimB l) (2 * (Real.pi - seg (beta l R))) R ∧ HasDerivAt (perimC l) (2 * (Real.pi - (1 - l) * seg (angleC R))) R ∧ HasDerivAt (areaB l) (R * deriv (perimB l) R) R ∧ HasDerivAt (areaC l) (R * deriv (perimC l) R) R := @BallDensity.radius_derivatives
#print axioms C145

end ContractCheck
end BallDensity
end
