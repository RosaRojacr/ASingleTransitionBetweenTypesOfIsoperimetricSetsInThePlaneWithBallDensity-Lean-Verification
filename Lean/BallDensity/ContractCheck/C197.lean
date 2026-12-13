import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C197 : ∀ l : ℝ, densityParam l → areaC l (rC l (p0 l)) < l*Real.pi := @BallDensity.lower_C_area
#print axioms C197

end ContractCheck
end BallDensity
end
