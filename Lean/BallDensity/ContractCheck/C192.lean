import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C192 : ∀ l R : ℝ, densityParam l → 0 < R → 4*Real.pi*l*areaC l R < (perimC l R)^2 := @BallDensity.perimC_sq_gt
#print axioms C192

end ContractCheck
end BallDensity
end
