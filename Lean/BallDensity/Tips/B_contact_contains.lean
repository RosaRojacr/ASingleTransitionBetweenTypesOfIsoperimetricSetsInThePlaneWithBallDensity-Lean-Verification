import BallDensity.Tips.B_two_intersections

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C097
theorem B_contact_contains : ∀ (l R : ℝ), densityParam l → 0 < R → unitDisk ⊆ repB l R ∧ ∀ P ∈ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerB l R) R, inner ℝ P (R⁻¹ • (P - centerB l R)) = (1 + R ^ 2 - ‖centerB l R‖ ^ 2) / (2 * R) ∧ (1 + R ^ 2 - ‖centerB l R‖ ^ 2) / (2 * R) = l ∧ InnerProductGeometry.angle P (P - centerB l R) = angleA l := by
  intro l R hl hr
  obtain ⟨_,_,hc,hsub⟩ := contact_geometry.1 l R hl hr
  refine ⟨hsub,?_⟩
  intro P hp
  have hin := hc.2 P hp
  have hu : ‖P‖ = 1 := by simpa [mem_sphere] using hp.1
  have hv : ‖P - centerB l R‖ = R := by simpa [mem_sphere,dist_eq_norm] using hp.2
  have he : (1+R^2-‖centerB l R‖^2)/(2*R) = l := by
    have h := norm_sub_sq_real P (centerB l R)
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hu] at hin
    rw [hu,hv] at h
    apply (div_eq_iff (by positivity : 2*R ≠ 0)).mpr
    linarith
  rw [he,real_inner_smul_right,hin]
  refine ⟨by field_simp, rfl, ?_⟩
  unfold InnerProductGeometry.angle angleA
  rw [hu,hv,hin,one_mul,mul_div_cancel_left₀ _ hr.ne']

end BallDensity
end
