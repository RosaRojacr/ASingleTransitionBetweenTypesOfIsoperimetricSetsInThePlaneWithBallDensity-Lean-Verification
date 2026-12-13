import Mathlib
import strict.Proof.strict_perimC_lower

noncomputable section
namespace BallDensity
open Set Real

-- C150. The deficit from a full disk is (1-l) times the lens area.
theorem growthC : ∀ (l R : ℝ), densityParam l → 0 < R →
    Real.pi * (1 + l) * R < perimC l R ∧ perimC l R < 2 * Real.pi * R ∧
    Real.pi * (1 + l) * R ^ 2 / 2 < areaC l R ∧ areaC l R < Real.pi * R ^ 2 := by
  intro l R hl hr
  have h := sub_pos.mpr hl.2
  have hπ := Real.pi_pos
  have ht := Real.arctan_pos.mpr hr
  obtain ⟨hb, hb'⟩ := strict_angleC_bounds R hr
  have cut : Real.pi / 2 - angleC R = Real.arctan R := by unfold angleC; ring
  have hs : ∀ x : ℝ, 0 < x → x < Real.pi / 2 → 0 < seg x := by
    intro x hx hx'
    rw [← seg_zero]
    exact seg_strictMono ⟨le_rfl, hπ.le⟩ ⟨hx.le, by linarith⟩ hx
  have lens : 0 < R^2 * seg (angleC R) + seg (Real.pi / 2 - angleC R) := by
    rw [cut]
    exact add_pos (mul_pos (sq_pos_of_pos hr) (hs _ hb hb')) (hs _ ht (Real.arctan_lt_pi_div_two _))
  have trig : Real.sin (Real.arctan R) * Real.cos (Real.arctan R) = R / (1 + R^2) := by
    rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity), mul_one]
  have half : R^2 * seg (angleC R) + seg (Real.pi / 2 - angleC R) < R^2 * (Real.pi / 2) := by
    rw [cut, seg, seg, angleC, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      mul_comm (Real.cos _) (Real.sin _), trig]
    have e : (1 + R^2) * (R / (1 + R^2)) = R := mul_div_cancel₀ _ (by positivity)
    linarith only [e, Real.arctan_lt_self hr, mul_pos (sq_pos_of_pos hr) ht]
  refine ⟨strict_perimC_lower l R hl hr, ?_, ?_, ?_⟩
  · unfold perimC
    linarith only [mul_pos hr (mul_pos h hb)]
  · unfold areaC
    linarith only [mul_lt_mul_of_pos_left half h]
  · unfold areaC
    linarith only [mul_pos h lens]

end BallDensity
end
