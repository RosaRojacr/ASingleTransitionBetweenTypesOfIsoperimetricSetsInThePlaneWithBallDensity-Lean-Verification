import BallDensity.Data.angle_constants

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C014
 theorem discriminant_positive : ∀ l R : ℝ, densityParam l → discr l R = (R - l) ^ 2 + (sineA l) ^ 2 ∧ 0 < discr l R := by
  intro l R hl
  rcases hl with ⟨hl0, hl1⟩
  unfold discr sineA
  have hroot : 0 ≤ 1 - l ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hl1) (show 0 < 1 + l by linarith)]
  have hsquare : Real.sqrt (1 - l ^ 2) ^ 2 = 1 - l ^ 2 := Real.sq_sqrt hroot
  have heq : R ^ 2 - 2 * l * R + 1 = (R - l) ^ 2 + Real.sqrt (1 - l ^ 2) ^ 2 := by
    rw [hsquare]
    ring
  have hspos : 0 < Real.sqrt (1 - l ^ 2) := Real.sqrt_pos.mpr (by
    nlinarith [mul_pos (sub_pos.mpr hl1) (show 0 < 1 + l by linarith)])
  constructor
  · exact heq
  · rw [heq]
    positivity

end BallDensity

end
