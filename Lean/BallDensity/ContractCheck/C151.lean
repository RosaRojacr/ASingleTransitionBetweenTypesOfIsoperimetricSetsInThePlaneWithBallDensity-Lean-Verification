import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C151 : ∀ l : ℝ, densityParam l → ContinuousOn (areaB l) (Set.Ici 0) ∧ ContinuousOn (perimB l) (Set.Ici 0) ∧ ContinuousOn (areaC l) (Set.Ici 0) ∧ ContinuousOn (perimC l) (Set.Ici 0) ∧ Tendsto (areaB l) atTop atTop ∧ Tendsto (perimB l) atTop atTop ∧ Tendsto (areaC l) atTop atTop ∧ Tendsto (perimC l) atTop atTop := @BallDensity.maps_unbounded_continuous
#print axioms C151

end ContractCheck
end BallDensity
end
