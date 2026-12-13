import Mathlib
import BallDensity.Geometry.finite_weighted_mass_iff

noncomputable section

namespace BallDensity

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- The defining weak-gradient tests give the same vector integral in every coordinate. -/
theorem gradient_tests_agree (E : Set Plane) (μ ν : PlaneGradient)
    (hμ : RepresentsGradient E μ) (hν : RepresentsGradient E ν)
    (φ : Plane → ℝ) (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (hcompact : HasCompactSupport φ) :
    ∀ i : Fin 2, (μ.integral φ (ContinuousLinearMap.lsmul ℝ ℝ)) i =
      (ν.integral φ (ContinuousLinearMap.lsmul ℝ ℝ)) i := by
  intro i
  rw [hμ.2 φ hφ hcompact i, hν.2 φ hφ hcompact i]

end BallDensity
end
