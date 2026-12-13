import BallDensity.Consequences.cmv_B_formula_change

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C135
theorem cmv_C_formula_change : ∀ l R : ℝ, densityParam l → 0 < R → let t := angleC R; R = 1/Real.tan t ∧ perimC l R = 2*(Real.pi-(1-l)*t)/Real.tan t ∧ areaC l R = (Real.pi-(1-l)*(t-Real.sin t*Real.cos t))/(Real.tan t)^2 - (1-l)*(Real.pi/2-t-Real.sin t*Real.cos t) := by
  intro l R hl hr t
  have ht : R = 1 / Real.tan t := by
    unfold t angleC
    rw [Real.tan_pi_div_two_sub,Real.tan_arctan,one_div,inv_inv]
  refine ⟨ht,?_,?_⟩
  · change 2 * R * (Real.pi - (1-l)*t) = _
    rw [ht]; ring
  · change R^2*(Real.pi-(1-l)*seg t) - (1-l)*seg (Real.pi/2-t) = _
    rw [ht,seg,seg, Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub]; ring

end BallDensity
end
