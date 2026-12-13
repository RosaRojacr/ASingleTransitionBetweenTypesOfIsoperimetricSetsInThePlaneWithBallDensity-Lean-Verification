import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C153 : ∀ l : ℝ, densityParam l → RayEquiv (areaB l) (l * Real.pi) ∧ RayEquiv (areaC l) 0 ∧ Set.BijOn (areaB l) (Set.Ioi 0) (Set.Ioi (l * Real.pi)) ∧ Set.BijOn (areaC l) (Set.Ioi 0) (Set.Ioi 0) := @BallDensity.area_radius_equiv
#print axioms C153

end ContractCheck
end BallDensity
end
