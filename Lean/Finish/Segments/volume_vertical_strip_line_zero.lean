import Finish.Segments.volume_ball_left_cap

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- A bounded portion of a vertical line is null for planar volume. -/
theorem volume_vertical_strip_line_zero (q a b : ℝ) :
    (volume : Measure Plane) {x : Plane | x 0 = q ∧ x 1 ∈ Set.Icc a b} = 0 := by
  let f : Plane → ℝ × ℝ := fun x => (x 0, x 1)
  have hf : MeasurePreserving f (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) := by
    exact (volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 2))
  let rect : Set (ℝ × ℝ) := {p | p.1 = q ∧ p.2 ∈ Set.Icc a b}
  have hpre : f ⁻¹' rect = {x : Plane | x 0 = q ∧ x 1 ∈ Set.Icc a b} := by
    ext x
    simp [f, rect]
  have hrect : (volume : Measure (ℝ × ℝ)) rect = 0 := by
    have hrect_eq : rect = ({q} : Set ℝ) ×ˢ Set.Icc a b := by
      ext p
      simp [rect]
    rw [hrect_eq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    simp
  calc
    (volume : Measure Plane) {x : Plane | x 0 = q ∧ x 1 ∈ Set.Icc a b} =
        (volume : Measure Plane) (f ⁻¹' rect) := by rw [hpre]
    _ = (volume : Measure (ℝ × ℝ)) rect :=
      hf.measure_preimage (by measurability)
    _ = 0 := hrect

end BallDensity.Finish
end
