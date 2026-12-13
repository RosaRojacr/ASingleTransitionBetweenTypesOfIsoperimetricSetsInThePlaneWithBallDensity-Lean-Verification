import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C049 : ∀ E F : Set Plane, AEset E F → (FinitePerim E ↔ FinitePerim F) ∧ reducedBoundary E = reducedBoundary F := @BallDensity.reducedBoundary_ae_congr
#print axioms C049

end ContractCheck
end BallDensity
end
