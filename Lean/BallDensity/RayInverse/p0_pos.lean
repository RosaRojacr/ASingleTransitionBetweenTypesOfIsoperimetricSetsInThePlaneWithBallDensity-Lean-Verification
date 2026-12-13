import BallDensity.RayInverse.profile_area_inverses

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem p0_pos (l : ℝ) (hl : densityParam l) : 0 < p0 l := by
  have := hl.1; unfold p0; positivity

end BallDensity
end
