import BallDensity.Inverse.cot_eq

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


theorem cot_inv (x : ℝ) : Real.cos (angleC x) / Real.sin (angleC x) = x := by
  rw [cot_eq, angleC, sub_sub_cancel, Real.tan_arctan]

end BallDensity
end
