import BallDensity.Calculus.pd

noncomputable section
namespace BallDensity
open Set Real Filter
open scoped Topology


-- C142
theorem perimeter_chain : ∀ (l R : ℝ), densityParam l → 0 < R → let t := beta l R; deriv (perimB l) R / 2 = Real.pi - t + (l - R) * deriv (beta l) R ∧ Real.pi - t + (l - R) * deriv (beta l) R = Real.pi - t + Real.sin t * Real.cos t ∧ Real.pi - t + Real.sin t * Real.cos t = Real.pi - seg t ∧ deriv (perimC l) R / 2 = Real.pi - (1 - l) * angleC R + (1 - l) * R / (1 + R ^ 2) ∧ Real.pi - (1 - l) * angleC R + (1 - l) * R / (1 + R ^ 2) = Real.pi - (1 - l) * seg (angleC R) := by
  intro l R hl hr
  dsimp only
  obtain ⟨hp, hq⟩ := pd l R hl hr
  rw [hp.deriv, hq.deriv, bproduct l R hl hr, seg, seg, (b_sincos R hr).2]
  constructor
  · ring
  · exact ⟨rfl, by ring, by ring, by ring⟩

end BallDensity
end
