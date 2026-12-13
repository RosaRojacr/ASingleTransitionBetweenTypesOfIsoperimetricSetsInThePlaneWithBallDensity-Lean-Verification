import Mathlib
import BallDensity.ContractCheck
import Next.Shapes.representativeB_iff

noncomputable section

namespace BallDensity

open Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- The sine quotient tends to one; this is the scalar chord factor in the disk normal limit. -/
theorem disk_sine_quotient_tendsto :
    Tendsto (fun r : ℝ => Real.sin r / r) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hlim := (Real.hasDerivAt_sin (0 : ℝ)).tendsto_slope
  have hfun : slope Real.sin 0 = (fun r : ℝ => Real.sin r / r) := by
    funext r
    rw [slope_def_field]
    simp [Real.sin_zero]
  rw [← hfun]
  simpa [Real.cos_zero] using hlim

end BallDensity
end
