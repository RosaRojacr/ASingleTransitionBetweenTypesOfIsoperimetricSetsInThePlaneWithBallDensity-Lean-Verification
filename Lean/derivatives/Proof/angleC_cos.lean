import derivatives.Proof.angleC_sin

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem angleC_cos (R : ℝ) :
    Real.cos (angleC R) = R / Real.sqrt (1 + R ^ 2) := by
  rw [angleC, Real.cos_pi_div_two_sub, Real.sin_arctan]

end BallDensity
end
