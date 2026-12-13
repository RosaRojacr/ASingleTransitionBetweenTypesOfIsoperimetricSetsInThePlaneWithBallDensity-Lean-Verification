import Finish.ArcSharp.closedSweep_eq_circlePoint_image

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The zero-angle case has exact Hausdorff length zero. -/
theorem closedSweep_h1_zero_checked (c : Plane) (r s : ℝ) :
    H1 (closedSweep c r s 0) = 0 := closedSweep_h1_zero c r s

end BallDensity.Finish
end
