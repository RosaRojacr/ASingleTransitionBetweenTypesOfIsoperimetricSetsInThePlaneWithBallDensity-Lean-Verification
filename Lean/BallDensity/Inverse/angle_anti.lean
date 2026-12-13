import BallDensity.Inverse.inv_cot

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


theorem angle_anti : StrictAnti angleC := by
  intro x y h
  exact sub_lt_sub_left (Real.arctan_strictMono h) _

end BallDensity
end
