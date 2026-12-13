import Finish.CircleH1.circlePoint_full_turn_eq_sphere

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The two closed semicircle images cover one full turn. -/
theorem circlePoint_full_turn_semicircle_cover
    (c : Plane) (r s : ℝ) :
    circlePoint c r s '' Set.Icc (-Real.pi) Real.pi =
      (circlePoint c r s '' Set.Icc (-Real.pi) 0) ∪
        (circlePoint c r s '' Set.Icc 0 Real.pi) := by
  exact circlePoint_adjacent_interval_image_union c r s (-Real.pi) 0 Real.pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

end BallDensity.Finish
end
