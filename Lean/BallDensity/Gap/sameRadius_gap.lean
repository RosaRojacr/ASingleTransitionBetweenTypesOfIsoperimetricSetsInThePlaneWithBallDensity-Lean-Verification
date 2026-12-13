import BallDensity.Gap.angle_gap_pos

noncomputable section
namespace BallDensity
open Real Set


-- C176
theorem sameRadius_gap : ∀ (l R : ℝ), densityParam l → 0 < R →
    2 * l * (angleA l - sineA l) < perimB l R - perimC l R ∧
    0 < 2 * l * (angleA l - sineA l) := by
  intro l R hl hR
  have h : gapX l R < sineA l ∧ gapX l R < R * angleC R := by
    rcases le_or_gt R l with h | h
    · obtain ⟨_, _, h1, _, h2⟩ := X_small l R hl hR h
      exact ⟨h1, h2⟩
    · obtain ⟨_, h1, h2, h3⟩ := X_large l R hl hR h
      exact ⟨h1, h2.trans_eq h3⟩
  have hx := mul_pos hl.1 (sub_pos.mpr h.1)
  have hy := mul_pos (sub_pos.mpr hl.2) (sub_pos.mpr h.2)
  have hz := (halfGap l R hl hR).1.trans (halfGap l R hl hR).2
  constructor
  · linarith only [hx, hy, hz]
  · linarith only [(angle_gap_pos l hl).2.2]

end BallDensity

end
