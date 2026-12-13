import Finish.BGeom.BouterArc_sweep

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000



/-- Strict disk membership on a unit circle is the strict side of its
signed first-coordinate cut. -/
theorem unit_circle_open_cut_scalar (x y d R : ℝ)
    (hd : 0 < d) (hunit : x ^ 2 + y ^ 2 = 1) :
    ((x - d) ^ 2 + y ^ 2 < R ^ 2 ↔
      (1 + d ^ 2 - R ^ 2) / (2 * d) < x) := by
  constructor
  · intro h
    apply (div_lt_iff₀ (by linarith : 0 < 2 * d)).2
    nlinarith [hunit, h]
  · intro h
    have h' := (div_lt_iff₀ (by linarith : 0 < 2 * d)).1 h
    nlinarith [hunit, h']

end BallDensity.Finish
end
