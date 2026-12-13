import joint.Proof.smooth_domains_open

noncomputable section
namespace BallDensity
open scoped ContDiff


-- Positivity and inverse-trigonometric domain facts used by the explicit formulas.
theorem joint_scalar_domains (l R : ℝ) (hl : densityParam l) :
    -1 < l ∧ l < 1 ∧ 0 < 1 - l ^ 2 ∧ 0 < sineA l ∧ 0 < discr l R := by
  rcases hl with ⟨hl0, hl1⟩
  have ha := angle_constants l ⟨hl0, hl1⟩
  have hd := discriminant_positive l R ⟨hl0, hl1⟩
  have hrad : 0 < 1 - l ^ 2 := Real.sqrt_pos.mp ha.2.2.2.2.1
  exact ⟨by linarith, hl1, hrad, ha.2.2.2.2.1, hd.2⟩

end BallDensity
end
