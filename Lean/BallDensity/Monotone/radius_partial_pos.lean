import BallDensity.Monotone.perim_deriv_bounds

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


-- C214
theorem radius_partial_pos : ∀ l R : ℝ, densityParam l → 0 < R → 0 < deriv (areaB l) R ∧ 0 < deriv (areaC l) R := by
  intro l R hl hr
  obtain ⟨hp, _, hb, _, _, hc, _⟩ := perim_deriv_bounds l R hl hr
  obtain ⟨_, _, a, b⟩ := radius_derivatives l R hl hr
  rw [a.deriv, b.deriv]
  exact ⟨mul_pos hr (by linarith), mul_pos hr (lt_trans (mul_pos Real.pi_pos (add_pos one_pos hl.1)) hc)⟩

end BallDensity
end
