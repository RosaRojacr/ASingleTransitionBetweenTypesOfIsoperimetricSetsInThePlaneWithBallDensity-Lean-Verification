import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C107 : StrictAntiOn radiusOfCangle (Set.Ioo 0 (Real.pi / 2)) ∧ Set.BijOn radiusOfCangle (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 0) ∧ (∀ R : ℝ, 0 < R → angleC R ∈ Set.Ioo 0 (Real.pi / 2) ∧ angleC R = Real.arctan (1 / R) ∧ angleC R = Real.pi / 2 - Real.arctan R ∧ radiusOfCangle (angleC R) = R) ∧ (∀ t ∈ Set.Ioo 0 (Real.pi / 2), angleC (radiusOfCangle t) = t) := @BallDensity.angleC_inverse
#print axioms C107

end ContractCheck
end BallDensity
end
