import Paper.Rotations.rotZero

namespace BallDensity.Paper
open Set MeasureTheory
open scoped symmDiff


/-- Successive rotations add their angles. -/
theorem rotCompose : ∀ t u : ℝ, ∀ X : Set Plane,
    rot t '' (rot u '' X) = rot (t + u) '' X := by
  intro t u X
  rw [Set.image_image]
  congr 1
  funext x
  ext i
  fin_cases i <;> simp [rot, e1, Real.cos_add, Real.sin_add] <;> ring

end BallDensity.Paper
