import Mathlib
import BallDensity.Data.discriminant_positive
import BallDensity.Geometry.finite_weighted_mass_iff

noncomputable section

namespace BallDensity

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

def axisPoint (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

theorem axisPoint_norm_sq (x y : ℝ) :
    ‖axisPoint x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [axisPoint, Fin.sum_univ_succ]

end BallDensity
end
