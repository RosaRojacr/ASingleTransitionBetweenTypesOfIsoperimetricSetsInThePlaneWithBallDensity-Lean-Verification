import derivatives.Proof.angle_derivatives

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem angleC_sin (R : ℝ) :
    Real.sin (angleC R) = 1 / Real.sqrt (1 + R ^ 2) := by
  rw [angleC, Real.sin_pi_div_two_sub, Real.cos_arctan]

end BallDensity
end
