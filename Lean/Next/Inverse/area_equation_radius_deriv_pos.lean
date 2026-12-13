import Next.Inverse.area_equation_joint_smooth

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


-- The scalar partials required for local inversion are genuinely nonzero on
-- positive radii; subtracting the prescribed area does not change them.
theorem area_equation_radius_deriv_pos (l v R : ℝ) (hl : densityParam l)
    (hR : 0 < R) :
    0 < deriv (fun r : ℝ => areaB l r - v) R ∧
      0 < deriv (fun r : ℝ => areaC l r - v) R := by
  simpa only [deriv_sub_const] using ContractCheck.C214 l R hl hR

end BallDensity
end
