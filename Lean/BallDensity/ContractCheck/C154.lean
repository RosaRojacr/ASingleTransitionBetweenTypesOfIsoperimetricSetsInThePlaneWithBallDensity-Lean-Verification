import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C154 : ∀ l : ℝ, densityParam l → RayEquiv (perimB l) (2 * l * Real.pi) ∧ RayEquiv (perimC l) 0 ∧ Set.BijOn (perimB l) (Set.Ioi 0) (Set.Ioi (2 * l * Real.pi)) ∧ Set.BijOn (perimC l) (Set.Ioi 0) (Set.Ioi 0) := @BallDensity.perimeter_radius_equiv
#print axioms C154

end ContractCheck
end BallDensity
end
