import BallDensity.Smooth.area_inverse_smooth

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
attribute [local fun_prop] Real.contDiff_arctan


-- C182
theorem perimeter_inverse_regular : ∀ l : ℝ, densityParam l → ContinuousOn (rB l) (Ici (p0 l)) ∧ ContinuousOn (rC l) (Ici (p0 l)) ∧ ContDiffOn ℝ ∞ (rB l) (Ioi (p0 l)) ∧ ContDiffOn ℝ ∞ (rC l) (Ioi (p0 l)) := by
  intro l hl
  obtain ⟨a,b,_⟩ := perimeter_radius_equiv l hl
  obtain ⟨_,ha,_,hb,_⟩ := endpoint_values l hl
  obtain ⟨ca,cb⟩ := inv_continuous l hl
  refine ⟨ca,cb,smoothInv a ha ?_ ?_,(smoothInv b hb ?_ ?_).mono (Ioi_subset_Ioi (p0_pos l hl).le)⟩
  · unfold perimB alpha beta; fun_prop
  · intro r hr
    have h := perim_deriv_bounds l r hl hr
    exact lt_of_lt_of_le (mul_pos two_pos h.1) h.2.2.1
  · unfold perimC angleC; fun_prop
  · intro r hr
    exact (mul_pos Real.pi_pos (add_pos one_pos hl.1)).trans (perim_deriv_bounds l r hl hr).2.2.2.2.2.1

end BallDensity
end
