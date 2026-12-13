import Mathlib
import BallDensity.ContractCheck
import Next.Inverse.areaInverse_joint_smooth

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

-- Check that the imported inverse handoff has the exact contract types.
example : ContractCheck.targetC215 := areaInverse_joint_smooth

end BallDensity
end
