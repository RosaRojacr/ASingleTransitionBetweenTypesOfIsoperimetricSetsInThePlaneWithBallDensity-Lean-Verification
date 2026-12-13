import contact.Proof.axisPoint_sub_norm_sq

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem e1_norm_sq : ‖e1‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [e1, Fin.sum_univ_succ]

end BallDensity
end
