import Finish.ArcMeasure.circlePoint_chord_sq

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The exact chord length induced by the Euclidean metric. -/
theorem circlePoint_chord_distance (c : Plane) (r ε θ φ : ℝ) (hε : ε ^ 2 = 1) :
    dist (circlePoint c r ε θ) (circlePoint c r ε φ) =
      |2 * r * Real.sin ((θ - φ) / 2)| := by
  rw [dist_eq_norm]
  have hsquare := circlePoint_chord_sq c r ε θ φ hε
  have hn := norm_nonneg (circlePoint c r ε θ - circlePoint c r ε φ)
  have habs := abs_nonneg (2 * r * Real.sin ((θ - φ) / 2))
  nlinarith [sq_abs (2 * r * Real.sin ((θ - φ) / 2))]

end BallDensity.Finish
end
