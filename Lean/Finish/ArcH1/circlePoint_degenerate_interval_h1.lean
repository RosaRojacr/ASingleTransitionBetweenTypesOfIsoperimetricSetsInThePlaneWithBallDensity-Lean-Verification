import Finish.ArcH1.circlePoint_interval_h1_bounds

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The degenerate closed interval has zero Hausdorff 1-measure. -/
theorem circlePoint_degenerate_interval_h1 (c : Plane) (r s a : ℝ) :
    Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a a) = 0 := by
  letI _hinst : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure Plane) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (by norm_num)
  rw [Set.Icc_self, image_singleton]
  simp

end BallDensity.Finish
end
