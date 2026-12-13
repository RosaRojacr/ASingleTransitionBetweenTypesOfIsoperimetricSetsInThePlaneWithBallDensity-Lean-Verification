import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C187 : ∀ l : ℝ, densityParam l → StrictAntiOn (commonAreaDiff l) (Ici (p0 l)) := @BallDensity.G_strictAnti
#print axioms C187

end ContractCheck
end BallDensity
end
