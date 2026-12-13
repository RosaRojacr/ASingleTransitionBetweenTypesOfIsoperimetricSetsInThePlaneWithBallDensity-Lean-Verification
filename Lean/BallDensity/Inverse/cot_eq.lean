import Mathlib
import BallDensity.AngleBase.beta_branches

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology

theorem cot_eq (x : ℝ) : Real.cos x / Real.sin x = Real.tan (Real.pi / 2 - x) := by
  rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]

end BallDensity
end
