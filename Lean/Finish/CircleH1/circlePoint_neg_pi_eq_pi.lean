import Finish.CircleH1.circlePoint_coord1

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The two endpoint parameters of a full turn represent the same point. -/
theorem circlePoint_neg_pi_eq_pi (c : Plane) (r s : ℝ) :
    circlePoint c r s (-Real.pi) = circlePoint c r s Real.pi := by
  ext i
  fin_cases i <;> simp [circlePoint, Real.cos_neg, Real.cos_pi, Real.sin_neg,
    Real.sin_pi]

end BallDensity.Finish
end
