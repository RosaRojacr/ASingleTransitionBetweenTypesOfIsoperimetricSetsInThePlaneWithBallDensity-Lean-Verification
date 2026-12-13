import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C147 : ∀ l : ℝ, densityParam l → StrictMonoOn (perimB l) (Set.Ici 0) ∧ StrictMonoOn (areaB l) (Set.Ici 0) ∧ StrictMonoOn (perimC l) (Set.Ici 0) ∧ StrictMonoOn (areaC l) (Set.Ici 0) := @BallDensity.radius_strictMono
#print axioms C147

end ContractCheck
end BallDensity
end
