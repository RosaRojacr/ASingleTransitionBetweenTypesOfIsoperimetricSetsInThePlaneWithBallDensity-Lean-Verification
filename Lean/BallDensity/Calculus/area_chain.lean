import BallDensity.Calculus.radius_derivatives

noncomputable section
namespace BallDensity
open Set Real Filter
open scoped Topology


-- C144
theorem area_chain : ∀ (l R : ℝ), densityParam l → 0 < R → let t := beta l R; let u := angleC R; deriv (areaB l) R = 2 * R * (Real.pi - seg t) + deriv (beta l) R * (deriv seg (t + angleA l) - R ^ 2 * deriv seg t) ∧ deriv (areaC l) R = 2 * R * (Real.pi - (1 - l) * seg u) + (1 - l) * deriv angleC R * (deriv seg (Real.pi / 2 - u) - R ^ 2 * deriv seg u) := by
  intro l R hl hr
  dsimp only
  obtain ⟨hp, hq, ha, hb⟩ := radius_derivatives l R hl hr
  obtain ⟨hx, hy⟩ := area_cancellations l R hl hr
  rw [ha.deriv, hb.deriv, hp.deriv, hq.deriv, hx, hy]
  constructor <;> ring

end BallDensity

end
