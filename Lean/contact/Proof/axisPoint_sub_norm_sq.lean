import contact.Proof.axisPoint_norm_sq

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem axisPoint_sub_norm_sq (x y d : ℝ) :
    ‖axisPoint x y - d • e1‖ ^ 2 = (x - d) ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [axisPoint, e1, Fin.sum_univ_succ]

end BallDensity
end
