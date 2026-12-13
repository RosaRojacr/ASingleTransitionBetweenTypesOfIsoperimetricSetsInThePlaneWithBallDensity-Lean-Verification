import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C075 : ∀ (ρ t : ℝ), 0 < ρ → t ∈ Set.Icc 0 Real.pi → segmentSweep ρ t = Metric.sphere (0 : (EuclideanSpace ℝ (Fin 2))) ρ ∩ circularSegment ρ t := @BallDensity.circularSegment_sweep
#print axioms C075

end ContractCheck
end BallDensity
end
