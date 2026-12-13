import Mathlib
import BallDensity.Geometry.finite_weighted_mass_iff

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

theorem rot_inv (t : ℝ) (x : Plane) : rot (-t) (rot t x) = x := by
  ext i
  fin_cases i <;> simp [rot, e1] <;> ring_nf <;>
    nlinarith only [congrArg (fun a => a * x 0) (Real.sin_sq_add_cos_sq t),
      congrArg (fun a => a * x 1) (Real.sin_sq_add_cos_sq t)]

end BallDensity
end
