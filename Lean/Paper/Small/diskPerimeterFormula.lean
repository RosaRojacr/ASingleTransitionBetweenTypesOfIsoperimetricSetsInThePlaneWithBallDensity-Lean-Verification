import Paper.Scope.explicitPersistence

namespace BallDensity.Paper

theorem diskPerimeterFormula (l r : ℝ) (hl : 0 < l) (hr : 0 ≤ r) :
    2 * l * Real.pi * r = 2 * Real.sqrt (Real.pi * l * (l * Real.pi * r ^ 2)) := by
  have h : Real.pi * l * (l * Real.pi * r ^ 2) = (l * Real.pi * r) ^ 2 := by ring
  rw [h, Real.sqrt_sq (mul_nonneg (mul_pos hl Real.pi_pos).le hr)]
  ring

end BallDensity.Paper
