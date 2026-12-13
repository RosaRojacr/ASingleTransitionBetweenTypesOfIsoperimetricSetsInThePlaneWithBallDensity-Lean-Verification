import Next.Shapes.contactLaw_B_center_alignment

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Origin rotations preserve the real inner product, via their isometry law. -/
theorem rot_inner (t : ℝ) (x y : Plane) :
    inner ℝ (rot t x) (rot t y) = inner ℝ x y := by
  let hIso := (rotation_geometric t Set.univ).1
  have hx : ‖rot t x‖ = ‖x‖ := by
    have h := hIso.dist_eq x 0
    simpa [dist_eq_norm, rot] using h
  have hy : ‖rot t y‖ = ‖y‖ := by
    have h := hIso.dist_eq y 0
    simpa [dist_eq_norm, rot] using h
  have hxy : ‖rot t x - rot t y‖ = ‖x - y‖ := by
    have h := hIso.dist_eq x y
    simpa [dist_eq_norm] using h
  have hrot := norm_sub_sq_real (rot t x) (rot t y)
  have hbase := norm_sub_sq_real x y
  rw [hx, hy, hxy] at hrot
  nlinarith

end BallDensity
end
