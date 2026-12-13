import Mathlib
import BallDensity.Inverse.angleC_inverse
import derivatives.Proof.b_sincos

noncomputable section
namespace BallDensity
open Set Real Filter
open scoped Topology

-- C110
theorem trig_coordinates : ∀ (l R : ℝ), densityParam l → 0 ≤ R → discr l R = R ^ 2 - 2 * l * R + 1 ∧ discr l R = (R - l) ^ 2 + sineA l ^ 2 ∧ 0 < discr l R ∧ centerB l R = Real.sqrt (discr l R) • e1 ∧ Real.sin (beta l R) = sineA l / Real.sqrt (discr l R) ∧ Real.cos (beta l R) = (R - l) / Real.sqrt (discr l R) ∧ alpha l R = beta l R + angleA l ∧ Real.sin (alpha l R) = R * sineA l / Real.sqrt (discr l R) ∧ Real.sin (alpha l R) = R * Real.sin (beta l R) ∧ Real.cos (alpha l R) = (l * R - 1) / Real.sqrt (discr l R) := by
  intro l R hl hR
  obtain ⟨_, _, hc, hs, hp, _⟩ := angle_constants l hl
  obtain ⟨hd, hd0⟩ := discriminant_positive l R hl
  have hsq : sineA l ^ 2 = 1 - l ^ 2 := by
    rw [sineA, Real.sq_sqrt (by nlinarith [hl.1, hl.2] : 0 ≤ 1 - l ^ 2)]
  have root : Real.sqrt (1 + ((R - l) / sineA l)^2) = Real.sqrt (discr l R) / sineA l := by
    have h : 1 + ((R - l) / sineA l)^2 = discr l R / sineA l ^ 2 := by
      rw [hd]; field_simp; ring
    rw [h, Real.sqrt_div hd0.le, Real.sqrt_sq hp.le]
  have hsin : Real.sin (beta l R) = sineA l / Real.sqrt (discr l R) := by
    rw [beta, Real.sin_pi_div_two_sub, Real.cos_arctan, root]
    field_simp
  have hcos : Real.cos (beta l R) = (R - l) / Real.sqrt (discr l R) := by
    rw [beta, Real.cos_pi_div_two_sub, Real.sin_arctan, root]
    field_simp
  have ha : Real.sin (alpha l R) = R * sineA l / Real.sqrt (discr l R) := by
    rw [alpha, Real.sin_add, hs, hc, hsin, hcos]; ring
  refine ⟨rfl, hd, hd0, ?_, hsin, hcos, rfl, ha, ?_, ?_⟩
  · rw [centerB, discr, show R ^ 2 + 1 - 2 * l * R = R ^ 2 - 2 * l * R + 1 by ring]
  · rw [ha, hsin, mul_div_assoc]
  · rw [alpha, Real.cos_add, hs, hc, hsin, hcos]
    field_simp
    nlinarith only [hsq]

end BallDensity
end
