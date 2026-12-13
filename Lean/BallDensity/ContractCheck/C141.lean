import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C141 : ∀ R : ℝ, 0 < R → Real.cos (angleC R) = R * Real.sin (angleC R) ∧ Real.sin (angleC R) * Real.cos (angleC R) = R / (1 + R ^ 2) := @BallDensity.b_sincos
#print axioms C141

end ContractCheck
end BallDensity
end
