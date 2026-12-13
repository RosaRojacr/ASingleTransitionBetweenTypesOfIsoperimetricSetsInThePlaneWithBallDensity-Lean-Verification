import Mathlib
import BallDensity.Data.discriminant_positive
import BallDensity.Arctan.phi_strictMono_right
import BallDensity.Segment.circularSegment_area_sample_angles
import BallDensity.Geometry.finite_weighted_mass_iff

noncomputable section

namespace BallDensity

open Real

/-- The C angle is strictly between zero and a right angle at positive radius. -/
theorem strict_angleC_bounds (R : ℝ) (hR : 0 < R) :
    0 < angleC R ∧ angleC R < Real.pi / 2 := by
  unfold angleC
  have hpos : 0 < Real.arctan R := Real.arctan_pos.mpr hR
  have hlt : Real.arctan R < Real.pi / 2 := Real.arctan_lt_pi_div_two R
  constructor <;> linarith [Real.pi_pos]

end BallDensity
end
