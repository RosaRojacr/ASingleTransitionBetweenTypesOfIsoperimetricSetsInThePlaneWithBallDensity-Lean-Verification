import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C142 : ∀ (l R : ℝ), densityParam l → 0 < R → let t := beta l R; deriv (perimB l) R / 2 = Real.pi - t + (l - R) * deriv (beta l) R ∧ Real.pi - t + (l - R) * deriv (beta l) R = Real.pi - t + Real.sin t * Real.cos t ∧ Real.pi - t + Real.sin t * Real.cos t = Real.pi - seg t ∧ deriv (perimC l) R / 2 = Real.pi - (1 - l) * angleC R + (1 - l) * R / (1 + R ^ 2) ∧ Real.pi - (1 - l) * angleC R + (1 - l) * R / (1 + R ^ 2) = Real.pi - (1 - l) * seg (angleC R) := @BallDensity.perimeter_chain
#print axioms C142

end ContractCheck
end BallDensity
end
