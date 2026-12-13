import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C199 : ∀ l p : ℝ, densityParam l → p0 l < p → 2*l*(angleA l-sineA l) < perimC l (rC l p)-perimC l (rB l p) ∧ perimC l (rC l p)-perimC l (rB l p) < 2*Real.pi*(rC l p-rB l p) := @BallDensity.uniform_radii
#print axioms C199

end ContractCheck
end BallDensity
end
