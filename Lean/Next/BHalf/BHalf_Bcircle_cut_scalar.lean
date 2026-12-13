import Next.BHalf.BHalf_unit_circle_cut_scalar

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- On the circle centered at `(d,0)`, the unit closed disk is the
opposite signed first-coordinate cut. -/
theorem BHalf_Bcircle_cut_scalar (x y d R : ℝ)
    (hd : 0 < d) (hcircle : (x - d) ^ 2 + y ^ 2 = R ^ 2) :
    (x ^ 2 + y ^ 2 ≤ 1 ↔
      x ≤ (1 + d ^ 2 - R ^ 2) / (2 * d)) := by
  constructor
  · intro h
    apply (le_div_iff₀ (by linarith : 0 < 2 * d)).2
    nlinarith [hcircle, h]
  · intro h
    have h' := (le_div_iff₀ (by linarith : 0 < 2 * d)).1 h
    nlinarith [hcircle, h']

end BallDensity
end
