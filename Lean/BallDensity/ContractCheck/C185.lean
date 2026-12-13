import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C185 : ∀ l p : ℝ, densityParam l → p0 l < p → HasDerivAt (fun q => areaB l (rB l q)) (rB l p) p ∧ HasDerivAt (fun q => areaC l (rC l q)) (rC l p) p := @BallDensity.area_at_perimeter_deriv
#print axioms C185

end ContractCheck
end BallDensity
end
