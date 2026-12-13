import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C213 : ∀ f ∈ ([areaB, perimB, areaC, perimC, beta, alpha, fun l _ => angleA l, fun l _ => sineA l] : List (ℝ → ℝ → ℝ)), ContDiffOn ℝ ∞ (Function.uncurry f) {z | Upos z} := @BallDensity.analytic_joint_smooth
#print axioms C213

end ContractCheck
end BallDensity
end
