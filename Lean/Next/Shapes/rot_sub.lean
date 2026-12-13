import Next.Shapes.rot_inner

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The rotation formula is linear in the point. -/
theorem rot_sub (t : ℝ) (x y : Plane) :
    rot t (x - y) = rot t x - rot t y := by
  ext i
  fin_cases i <;> simp [rot, e1] <;> ring

end BallDensity
end
