import BallDensity.Zero.G_strictAnti

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C201
theorem G_affine_upper : ∀ l p : ℝ, densityParam l → p0 l ≤ p → commonAreaDiff l p ≤ commonAreaDiff l (p0 l) - (l*(angleA l-sineA l)/Real.pi)*(p-p0 l) := by
  intro l p hl hp
  rcases hp.eq_or_lt with rfl|h
  · simp
  exact ((crossing_data l hl).1 p h).le

end BallDensity
end
