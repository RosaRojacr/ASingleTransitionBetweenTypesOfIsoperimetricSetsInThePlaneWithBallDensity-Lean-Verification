import Mathlib
import BallDensity.Calculus.area_chain
import BallDensity.StrictC.strict_of_realization

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology

-- C146
theorem perim_deriv_bounds : ∀ (l R : ℝ), densityParam l → 0 < R → 0 < seg (angleA l) ∧ seg (angleA l) ≤ Real.pi - seg (beta l R) ∧ 2 * seg (angleA l) ≤ deriv (perimB l) R ∧ 0 < seg (angleC R) ∧ seg (angleC R) < Real.pi / 2 ∧ Real.pi * (1 + l) < deriv (perimC l) R ∧ deriv (perimC l) R < 2 * Real.pi := by
  intro l R hl hr
  obtain ⟨ha, ha', _⟩ := angle_constants l hl
  obtain ⟨hb, hb'⟩ := ((beta_inverse l hl).2.1 R hr.le).2.1
  obtain ⟨hc, hc'⟩ := strict_angleC_bounds R hr
  have hπ := Real.pi_pos
  have pos (x : ℝ) (hx : 0 < x) (hx' : x < Real.pi / 2) : 0 < seg x := by
    have hh := seg_strictMono (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, hπ.le⟩)
      (show x ∈ Icc 0 Real.pi from ⟨hx.le, by linarith⟩) hx
    rwa [seg_zero] at hh
  have hS := seg_strictMono.monotoneOn (show beta l R ∈ Icc 0 Real.pi from ⟨hb.le, by linarith⟩)
    (show Real.pi - angleA l ∈ Icc 0 Real.pi by constructor <;> linarith) hb'
  rw [seg_supp] at hS
  have ht := seg_strictMono (show angleC R ∈ Icc 0 Real.pi from ⟨hc.le, by linarith⟩)
    (show Real.pi / 2 ∈ Icc 0 Real.pi by constructor <;> linarith) hc'
  rw [seg_semicircle] at ht
  obtain ⟨p, q, _⟩ := radius_derivatives l R hl hr
  rw [p.deriv, q.deriv]
  have u := sub_pos.mpr hl.2
  refine ⟨pos _ ha ha', by linarith, by linarith, pos _ hc hc', ht, ?_, ?_⟩
  · linarith only [mul_lt_mul_of_pos_left ht u]
  · linarith only [mul_pos u (pos _ hc hc')]

end BallDensity
end
