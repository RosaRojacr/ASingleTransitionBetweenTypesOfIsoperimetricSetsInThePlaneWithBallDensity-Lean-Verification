import BallDensity.Inverse.angle_anti

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


theorem beta_anti (l : ℝ) (hl : densityParam l) : StrictAnti (beta l) := by
  have hs := (angle_constants l hl).2.2.2.2.1
  intro x y h
  exact angle_anti (div_lt_div_of_pos_right (sub_lt_sub_right h l) hs)

end BallDensity
end
