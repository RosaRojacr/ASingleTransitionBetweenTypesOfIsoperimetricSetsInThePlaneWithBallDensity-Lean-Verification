import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C198 : ∀ l : ℝ, densityParam l → 0 < commonAreaDiff l (p0 l) := @BallDensity.G_lower_pos
#print axioms C198

end ContractCheck
end BallDensity
end
