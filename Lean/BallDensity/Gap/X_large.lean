import BallDensity.Gap.X_small

noncomputable section
namespace BallDensity
open Real Set


-- C174
theorem X_large : ∀ (l R : ℝ), densityParam l → 0 < R → l < R →
    gapX l R = phi (R - l) (sineA l) ∧ gapX l R < sineA l ∧ gapX l R < phi R 1 ∧
    phi R 1 = R * angleC R := by
  intro l R hl hR hRl
  obtain ⟨hs, hs1⟩ := (angle_constants l hl).2.2.2.2
  have hd := sub_pos.mpr hRl
  have he : gapX l R = phi (R - l) (sineA l) := by
    unfold gapX beta phi
    rw [← Real.arctan_inv_of_pos (div_pos hd hs), inv_div]
  have step : phi (R - l) (sineA l) < phi R (sineA l) :=
    phi_strictMono_left _ hs (mem_Ioi.mpr hd) (mem_Ioi.mpr hR) (sub_lt_self R hl.1)
  have last : phi R (sineA l) < phi R 1 :=
    phi_strictMono_right R hR (mem_Ioi.mpr hs) (mem_Ioi.mpr one_pos) hs1
  rw [he]
  refine ⟨rfl, phi_lt_y _ _ hd hs, step.trans last, ?_⟩
  rw [phi, one_div, Real.arctan_inv_of_pos hR, angleC]

end BallDensity
end
