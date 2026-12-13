import Next.CMV.cmv_exhaust_orbits

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000

theorem C225 : ContractCheck.targetC225 := @cmv_exhaust_orbits
#print axioms C225

end BallDensity

end
