import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C071 : ∀ (l : ℝ) (E : Set Plane), (0 < l ∧ l < 1) → NullMeasurableSet E (volume : Measure Plane) → ((∫⁻ x in E, ENNReal.ofReal (planeDensity l x) ∂volume) < ⊤ ↔ (volume : Measure Plane) E < ⊤) := @BallDensity.finite_weighted_mass_iff
#print axioms C071

end ContractCheck
end BallDensity
end
