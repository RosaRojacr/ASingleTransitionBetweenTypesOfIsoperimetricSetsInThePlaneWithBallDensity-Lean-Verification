import contact.Proof.e1_norm_sq

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem axis_center_norm_sq (d : ℝ) : ‖d • e1‖ ^ 2 = d ^ 2 := by
  have he1 : ‖e1‖ = 1 := by
    nlinarith [e1_norm_sq, norm_nonneg e1]
  rw [norm_smul, he1]
  simp [Real.norm_eq_abs, sq_abs]

end BallDensity
end
