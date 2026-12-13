import Finish.CircleH1.circlePoint_coord0

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem circlePoint_coord1 (c : Plane) (r s θ : ℝ) :
    (circlePoint c r s θ) 1 = c 1 + r * Real.sin θ := by
  simp [circlePoint]

end BallDensity.Finish
end
