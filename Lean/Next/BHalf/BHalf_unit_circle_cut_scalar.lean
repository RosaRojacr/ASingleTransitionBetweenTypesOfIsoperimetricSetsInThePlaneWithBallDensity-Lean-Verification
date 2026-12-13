import Mathlib
import BallDensity.ContractCheck
import Next.BCuts.Bsin_pi_sub

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- On the unit circle centered at the origin, the closed disk centered at
`(d,0)` cuts at the signed first-coordinate threshold. -/
theorem BHalf_unit_circle_cut_scalar (x y d R : ℝ)
    (hd : 0 < d) (hunit : x ^ 2 + y ^ 2 = 1) :
    ((x - d) ^ 2 + y ^ 2 ≤ R ^ 2 ↔
      (1 + d ^ 2 - R ^ 2) / (2 * d) ≤ x) := by
  constructor
  · intro h
    apply (div_le_iff₀ (by linarith : 0 < 2 * d)).2
    nlinarith [hunit, h]
  · intro h
    have h' := (div_le_iff₀ (by linarith : 0 < 2 * d)).1 h
    nlinarith [hunit, h']

end BallDensity
end
