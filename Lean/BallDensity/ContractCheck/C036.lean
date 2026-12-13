import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C036 : ∀ (E : Set Plane) (μ : PlaneGradient), RepresentsGradient E μ → ∀ i : Fin 2, (gradComponent μ i).totalVariation Set.univ < ⊤ ∧ ∀ K : Set Plane, IsCompact K → (gradComponent μ i).totalVariation K < ⊤ := @BallDensity.gradientComponents_finite
#print axioms C036

end ContractCheck
end BallDensity
end
