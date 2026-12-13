import BallDensity.Gap.halfGap

noncomputable section
namespace BallDensity
open Real Set


-- C173
theorem X_small : ∀ (l R : ℝ), densityParam l → 0 < R → R ≤ l → gapX l R ≤ 0 ∧
    0 < sineA l ∧ gapX l R < sineA l ∧ 0 < R * angleC R ∧ gapX l R < R * angleC R := by
  intro l R hl hR hRl
  have hx : gapX l R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hRl)
    (sub_pos.mpr (Real.arctan_lt_pi_div_two _)).le
  have hs := (angle_constants l hl).2.2.2.2.1
  have hc : 0 < R * angleC R := mul_pos hR (sub_pos.mpr (Real.arctan_lt_pi_div_two _))
  exact ⟨hx, hs, hx.trans_lt hs, hc, hx.trans_lt hc⟩

end BallDensity
end
