import Mathlib
import BallDensity.Tips.C_orthogonal

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C101
theorem B_triangle : ∀ (l R : ℝ), densityParam l → 0 < R → let P := Btip l R 1; let c := centerB l R; InnerProductGeometry.angle P c = Real.pi - alpha l R ∧ InnerProductGeometry.angle (-P) (c - P) = angleA l ∧ InnerProductGeometry.angle (-c) (P - c) = beta l R ∧ alpha l R = beta l R + angleA l ∧ R = Real.sin (Real.pi - alpha l R) / Real.sin (beta l R) ∧ R = Real.sin (alpha l R) / Real.sin (beta l R) := by
  intro l R hl hr P c
  obtain ⟨_,_,hdisc,he,hs,hcos,hα,_,hss,hcc⟩ := trig_coordinates l R hl hr.le
  obtain ⟨_,⟨hβ,_⟩,hu,_⟩ := (beta_inverse l hl).2.1 R hr.le
  have hπ : alpha l R ≤ Real.pi := by
    have hh := ((beta_inverse l hl).2.1 R hr.le).2.1.2
    linarith
  have ha : 0 < alpha l R := hα.symm ▸ add_pos hβ (angle_constants l hl).1
  have hp : P ∈ contacts c R := by
    unfold contacts P c; rw [(B_two_intersections l R hl hr).2.2.2]; simp
  have hu1 : ‖P‖ = 1 := by simpa [mem_sphere] using hp.1
  have hv : ‖P - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hp.2
  have hin : inner ℝ P (P-c) = R*l := (contact_geometry.1 l R hl hr).2.2.1.2 P hp
  have hd : ‖c‖ = Real.sqrt (discr l R) := by
    rw [show c = _ from he, norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp [e1]
  have hi : inner ℝ P c = 1-R*l := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hu1] at hin; linarith
  have hn : Real.sin (beta l R) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ hu).ne'
  refine ⟨?_,?_,?_,hα,?_,?_⟩
  · unfold InnerProductGeometry.angle
    rw [hu1,one_mul,hd,hi, ← Real.arccos_cos (sub_nonneg.mpr hπ) (sub_le_self _ ha.le), Real.cos_pi_sub,hcc]
    congr 1; ring
  · rw [← neg_sub P c, InnerProductGeometry.angle_neg_neg]
    exact ((B_contact_contains l R hl hr).2 P hp).2.2
  · unfold InnerProductGeometry.angle
    rw [norm_neg, hd, hv,inner_neg_left,inner_sub_right,real_inner_comm P c,hi,real_inner_self_eq_norm_sq,hd,Real.sq_sqrt hdisc.le,
      ← Real.arccos_cos hβ.le hu.le,hcos]
    congr 1
    have hne := (Real.sqrt_pos.mpr hdisc).ne'
    field_simp
    unfold discr
    ring
  · rw [Real.sin_pi_sub,hss,mul_div_cancel_right₀ _ hn]
  · rw [hss,mul_div_cancel_right₀ _ hn]

end BallDensity

end
