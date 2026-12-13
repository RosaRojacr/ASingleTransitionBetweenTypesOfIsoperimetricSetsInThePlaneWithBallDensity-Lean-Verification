import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C139 : ∀ l : ℝ, densityParam l → areaB l 0 = l*Real.pi ∧ perimB l 0 = 2*l*Real.pi ∧ areaC l 0 = 0 ∧ perimC l 0 = 0 ∧ angleC 0 = Real.pi/2 ∧ ContinuousWithinAt (areaB l) (Ici 0) 0 ∧ ContinuousWithinAt (perimB l) (Ici 0) 0 ∧ ContinuousWithinAt (areaC l) (Ici 0) 0 ∧ ContinuousWithinAt (perimC l) (Ici 0) 0 := @BallDensity.endpoint_values
#print axioms C139

end ContractCheck
end BallDensity
end
