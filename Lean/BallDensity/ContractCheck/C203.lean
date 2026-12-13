import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C203 : ∀ l : ℝ, densityParam l → (∃! p : ℝ, p0 l < p ∧ commonAreaDiff l p = 0) ∧ p0 l < pZero l ∧ commonAreaDiff l (pZero l) = 0 ∧ (∀ p ∈ Ico (p0 l) (pZero l), 0 < commonAreaDiff l p) ∧ (∀ p ∈ Ioi (pZero l), commonAreaDiff l p < 0) := @BallDensity.unique_perimeter_zero
#print axioms C203

end ContractCheck
end BallDensity
end
