import BallDensity.StrictC.growthC

noncomputable section
namespace BallDensity
open Set Real


-- C191
theorem ratio_lower : ∀ l R : ℝ, densityParam l → 0 < R → 0 < areaC l R ∧
    4*Real.pi*l < Real.pi*(1+l)^2 ∧ Real.pi*(1+l)^2 < (perimC l R)^2 / areaC l R := by
  intro l R hl hr
  obtain ⟨hp, _, ha, hu⟩ := growthC l R hl hr
  have hπ := Real.pi_pos
  have hl0 := hl.1
  have ha0 := lt_trans (by positivity) ha
  refine ⟨ha0, ?_, (lt_div_iff₀ ha0).mpr ?_⟩
  · linarith only [mul_pos hπ (sq_pos_of_pos (sub_pos.mpr hl.2))]
  calc
    _ < Real.pi*(1+l)^2 * (Real.pi*R^2) := mul_lt_mul_of_pos_left hu (by positivity)
    _ = (Real.pi * (1 + l) * R)^2 := by ring
    _ < _ := pow_lt_pow_left₀ hp (by positivity) (by decide)

end BallDensity
end
