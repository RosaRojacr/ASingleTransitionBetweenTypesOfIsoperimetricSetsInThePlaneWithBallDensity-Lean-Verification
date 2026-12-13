import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C191 : ∀ l R : ℝ, densityParam l → 0 < R → 0 < areaC l R ∧ 4*Real.pi*l < Real.pi*(1+l)^2 ∧ Real.pi*(1+l)^2 < (perimC l R)^2 / areaC l R := @BallDensity.ratio_lower
#print axioms C191

end ContractCheck
end BallDensity
end
