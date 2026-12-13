import BallDensity.Calculus.area_cancellations

noncomputable section
namespace BallDensity
open Set Real Filter
open scoped Topology


-- C145
theorem radius_derivatives : ∀ (l R : ℝ), densityParam l → 0 < R → HasDerivAt (perimB l) (2 * (Real.pi - seg (beta l R))) R ∧ HasDerivAt (perimC l) (2 * (Real.pi - (1 - l) * seg (angleC R))) R ∧ HasDerivAt (areaB l) (R * deriv (perimB l) R) R ∧ HasDerivAt (areaC l) (R * deriv (perimC l) R) R := by
  intro l R hl hr
  obtain ⟨hp, hq⟩ := pd l R hl hr
  obtain ⟨hb, hc⟩ := angle_derivatives l R hl hr
  obtain ⟨hx, hy⟩ := area_cancellations l R hl hr
  simp only [(seg_deriv _).deriv] at hx hy
  have dr : HasDerivAt (fun r : ℝ => r^2) (2*R) R := by
    convert (hasDerivAt_id' R).pow 2 using 1 <;> norm_num
  refine ⟨hp, hq, ?_, ?_⟩
  · have d := ((dr.mul (((seg_deriv (beta l R)).comp R hb).const_sub Real.pi)).add
      ((seg_deriv (beta l R + angleA l)).comp R (hb.add_const (angleA l)))).sub_const ((1-l)*Real.pi)
    apply d.congr_deriv
    rw [hp.deriv, Function.comp_apply]
    linear_combination (-sineA l / discr l R) * hx
  · have d := (dr.mul ((((seg_deriv (angleC R)).comp R hc).const_mul (1-l)).const_sub Real.pi)).sub
      (((seg_deriv (Real.pi / 2 - angleC R)).comp R (hc.const_sub (Real.pi / 2))).const_mul (1-l))
    apply d.congr_deriv
    rw [hq.deriv, Function.comp_apply]
    linear_combination (1-l) * (-1 / (1+R^2)) * hy

end BallDensity
end
