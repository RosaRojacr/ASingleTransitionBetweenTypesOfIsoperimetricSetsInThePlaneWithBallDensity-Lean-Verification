import Paper.Scope.explicitPersistence

namespace BallDensity.Paper
open Set MeasureTheory

theorem rot_origin (t : ℝ) : rot t (0 : Plane) = 0 := by
  ext i
  fin_cases i <;> simp [rot]

end BallDensity.Paper
