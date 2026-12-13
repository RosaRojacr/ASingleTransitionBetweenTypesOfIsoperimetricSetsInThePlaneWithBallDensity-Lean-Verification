import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C146 : ∀ (l R : ℝ), densityParam l → 0 < R → 0 < seg (angleA l) ∧ seg (angleA l) ≤ Real.pi - seg (beta l R) ∧ 2 * seg (angleA l) ≤ deriv (perimB l) R ∧ 0 < seg (angleC R) ∧ seg (angleC R) < Real.pi / 2 ∧ Real.pi * (1 + l) < deriv (perimC l) R ∧ deriv (perimC l) R < 2 * Real.pi := @BallDensity.perim_deriv_bounds
#print axioms C146

end ContractCheck
end BallDensity
end
