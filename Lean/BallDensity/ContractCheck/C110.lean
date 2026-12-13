import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C110 : ∀ (l R : ℝ), densityParam l → 0 ≤ R → discr l R = R ^ 2 - 2 * l * R + 1 ∧ discr l R = (R - l) ^ 2 + sineA l ^ 2 ∧ 0 < discr l R ∧ centerB l R = Real.sqrt (discr l R) • e1 ∧ Real.sin (beta l R) = sineA l / Real.sqrt (discr l R) ∧ Real.cos (beta l R) = (R - l) / Real.sqrt (discr l R) ∧ alpha l R = beta l R + angleA l ∧ Real.sin (alpha l R) = R * sineA l / Real.sqrt (discr l R) ∧ Real.sin (alpha l R) = R * Real.sin (beta l R) ∧ Real.cos (alpha l R) = (l * R - 1) / Real.sqrt (discr l R) := @BallDensity.trig_coordinates
#print axioms C110

end ContractCheck
end BallDensity
end
