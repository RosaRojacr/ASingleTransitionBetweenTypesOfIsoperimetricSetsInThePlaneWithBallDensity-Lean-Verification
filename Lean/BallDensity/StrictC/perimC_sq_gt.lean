import BallDensity.StrictC.ratio_lower

noncomputable section
namespace BallDensity
open Set Real


-- C192
theorem perimC_sq_gt : ∀ l R : ℝ, densityParam l → 0 < R →
    4*Real.pi*l*areaC l R < (perimC l R)^2 := by
  intro l R hl hr
  obtain ⟨h, h₁, h₂⟩ := ratio_lower l R hl hr
  exact (lt_div_iff₀ h).mp (h₁.trans h₂)

end BallDensity
end
