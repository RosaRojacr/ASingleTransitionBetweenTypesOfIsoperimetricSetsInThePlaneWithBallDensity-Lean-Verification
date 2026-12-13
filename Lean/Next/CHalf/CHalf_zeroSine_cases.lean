import Next.CHalf.CHalf_CouterArc_eq

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem CHalf_zeroSine_cases {x y : ℝ} (hcircle : x ^ 2 + y ^ 2 = 1)
    (hy : y = 0) : x = 1 ∨ x = -1 := by
  have hx : x ^ 2 = 1 := by simpa [hy] using hcircle
  rcases le_total x 0 with hxnonpos | hxnonneg
  · right
    nlinarith [sq_nonneg (x + 1)]
  · left
    nlinarith [sq_nonneg (x - 1)]

end BallDensity
end
