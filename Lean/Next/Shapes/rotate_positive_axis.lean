import Next.Shapes.unit_circle_angle

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- A vector of length `d` can be rotated from the positive first axis. -/
theorem rotate_positive_axis (c : Plane) (d : ℝ)
    (hd : 0 < d) (hc : ‖c‖ = d) :
    ∃ t : ℝ, rot t (d • e1) = c := by
  have hcoord : c 0 ^ 2 + c 1 ^ 2 = d ^ 2 := by
    have hnorm := EuclideanSpace.norm_sq_eq c
    rw [hc] at hnorm
    simpa [Fin.sum_univ_succ] using hnorm.symm
  have hxy : (c 0 / d) ^ 2 + (c 1 / d) ^ 2 = 1 := by
    field_simp [hd.ne']
    nlinarith [hcoord]
  obtain ⟨t, htcos, htsin⟩ := unit_circle_angle (c 0 / d) (c 1 / d) hxy
  refine ⟨t, ?_⟩
  ext i
  fin_cases i <;> simp [rot, e1, htcos, htsin] <;> field_simp

end BallDensity
end
