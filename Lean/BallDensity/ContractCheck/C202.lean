import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C202 : ∀ l : ℝ, densityParam l → Tendsto (commonAreaDiff l) atTop atBot := @BallDensity.G_tendsto_atBot
#print axioms C202

end ContractCheck
end BallDensity
end
