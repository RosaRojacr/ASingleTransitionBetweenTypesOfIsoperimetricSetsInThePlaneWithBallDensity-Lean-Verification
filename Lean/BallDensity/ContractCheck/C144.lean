import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C144 : ∀ (l R : ℝ), densityParam l → 0 < R → let t := beta l R; let u := angleC R; deriv (areaB l) R = 2 * R * (Real.pi - seg t) + deriv (beta l) R * (deriv seg (t + angleA l) - R ^ 2 * deriv seg t) ∧ deriv (areaC l) R = 2 * R * (Real.pi - (1 - l) * seg u) + (1 - l) * deriv angleC R * (deriv seg (Real.pi / 2 - u) - R ^ 2 * deriv seg u) := @BallDensity.area_chain
#print axioms C144

end ContractCheck
end BallDensity
end
