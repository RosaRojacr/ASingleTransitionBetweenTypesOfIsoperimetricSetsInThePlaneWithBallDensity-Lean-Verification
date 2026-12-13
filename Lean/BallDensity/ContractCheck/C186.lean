import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C186 : ∀ l p : ℝ, densityParam l → p0 l < p → HasDerivAt (commonAreaDiff l) (rB l p-rC l p) p ∧ rB l p-rC l p < 0 := @BallDensity.commonAreaDiff_deriv
#print axioms C186

end ContractCheck
end BallDensity
end
