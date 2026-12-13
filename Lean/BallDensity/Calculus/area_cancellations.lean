import BallDensity.Calculus.perimeter_chain

noncomputable section
namespace BallDensity
open Set Real Filter
open scoped Topology


-- C143
theorem area_cancellations : ∀ (l R : ℝ), densityParam l → 0 < R → deriv seg (beta l R + angleA l) - R ^ 2 * deriv seg (beta l R) = 0 ∧ deriv seg (Real.pi / 2 - angleC R) - R ^ 2 * deriv seg (angleC R) = 0 := by
  intro l R hl hr
  have hs := (trig_coordinates l R hl hr.le).2.2.2.2.2.2.2.2.1
  rw [alpha] at hs
  simp only [(seg_deriv _).deriv, hs, Real.sin_pi_div_two_sub, (b_sincos R hr).1]
  constructor <;> ring

end BallDensity
end
