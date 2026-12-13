import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C109 : ∀ l : ℝ, densityParam l → Tendsto (beta l) atTop (𝓝 0) ∧ repB l 0 = unitDisk ∧ (∀ R : ℝ, 0 ≤ R → (beta l R = Real.pi - angleA l ↔ R = 0)) ∧ Tendsto angleC atTop (𝓝 0) ∧ Tendsto angleC (𝓝[>] 0) (𝓝 (Real.pi / 2)) ∧ Tendsto radiusOfCangle (𝓝[>] 0) atTop ∧ Tendsto radiusOfCangle (𝓝[<] (Real.pi / 2)) (𝓝 0) := @BallDensity.angular_endpoints
#print axioms C109

end ContractCheck
end BallDensity
end
