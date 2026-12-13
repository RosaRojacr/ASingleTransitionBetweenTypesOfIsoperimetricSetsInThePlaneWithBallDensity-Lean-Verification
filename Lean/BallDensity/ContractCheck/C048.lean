import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C048 : ∀ (l : ℝ) (E : Set Plane), (0 < l ∧ l < 1) → admissible E → weightedArea l E = l * ((volume : Measure Plane) (E ∩ unitDisk)).toReal + ((volume : Measure Plane) (E \ unitDisk)).toReal := @BallDensity.area_split
#print axioms C048

end ContractCheck
end BallDensity
end
