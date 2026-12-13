import BallDensity.Geometry.density_interface

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C030
 theorem unit_circle_null : (volume : Measure Plane) (Metric.sphere 0 1) = 0 := by
  have hball : (volume : Measure Plane) {x | ‖x‖ ≤ 1} =
      (volume : Measure Plane) {x | ‖x‖ < 1} := by
    simpa using
      (MeasureTheory.measure_le_eq_lt (volume : Measure Plane)
        norm_zero (fun x => norm_neg x) (fun x y => norm_add_le x y)
        (fun hx => norm_eq_zero.mp hx) (fun r x => norm_smul_le r x) 1)
  have hvolume : (volume : Measure Plane) (Metric.closedBall (0 : Plane) 1) =
      (volume : Measure Plane) (Metric.ball 0 1) := by
    simpa [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] using hball
  have hfinite : (volume : Measure Plane) (Metric.ball (0 : Plane) 1) ≠ ⊤ :=
    ne_of_lt MeasureTheory.measure_ball_lt_top
  have hnull : NullMeasurableSet (Metric.ball (0 : Plane) 1) (volume : Measure Plane) :=
    measurableSet_ball.nullMeasurableSet
  have hdiff : (volume : Measure Plane)
      (Metric.closedBall (0 : Plane) 1 \ Metric.ball 0 1) = 0 := by
    rw [MeasureTheory.measure_sdiff Metric.ball_subset_closedBall hnull hfinite]
    rw [hvolume]
    simp
  rw [← Metric.closedBall_sdiff_ball]
  exact hdiff

end BallDensity
end
