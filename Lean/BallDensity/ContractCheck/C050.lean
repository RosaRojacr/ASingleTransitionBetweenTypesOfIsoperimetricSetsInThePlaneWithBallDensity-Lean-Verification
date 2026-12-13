import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C050 : ∀ (l : ℝ) (E F : Set Plane), AEset E F → (admissible E ↔ admissible F) ∧ weightedArea l E = weightedArea l F ∧ weightedPerimeter l E = weightedPerimeter l F := @BallDensity.functionals_ae_congr
#print axioms C050

end ContractCheck
end BallDensity
end
