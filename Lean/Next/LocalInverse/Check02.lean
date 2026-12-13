import Next.LocalInverse.Check01

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000

example : ContractCheck.targetC217 := local_area_inverse_gluing

end BallDensity
end
