import BallDensity.Gap.X_large

noncomputable section
namespace BallDensity
open Real Set


-- C175
theorem angle_gap_pos : ∀ l : ℝ, densityParam l → sineA l = Real.sin (angleA l) ∧
    sineA l < angleA l ∧ 0 < l * (angleA l - sineA l) := by
  intro l hl
  obtain ⟨ha, _, _, he, _, _⟩ := angle_constants l hl
  have h : sineA l < angleA l := he ▸ Real.sin_lt ha
  exact ⟨he.symm, h, mul_pos hl.1 (sub_pos.mpr h)⟩

end BallDensity
end
