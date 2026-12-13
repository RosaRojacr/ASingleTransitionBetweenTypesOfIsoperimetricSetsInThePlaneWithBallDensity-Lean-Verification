import Paper.Scope.explicitPersistence

namespace BallDensity.Paper
open Set MeasureTheory
open scoped symmDiff

/-- Rotation by zero fixes every set. -/
theorem rotZero : ∀ X : Set Plane, rot 0 '' X = X := by
  intro X
  have h : rot 0 = id := by
    funext x
    ext i
    fin_cases i <;> simp [rot, e1]
  rw [h, Set.image_id]

end BallDensity.Paper
