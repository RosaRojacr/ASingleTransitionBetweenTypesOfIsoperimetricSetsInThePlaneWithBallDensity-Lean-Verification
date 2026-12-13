import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C030 : (volume : Measure Plane) (Metric.sphere 0 1) = 0 := @BallDensity.unit_circle_null
#print axioms C030

end ContractCheck
end BallDensity
end
