import derivatives.Proof.angleC_cos

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C141
 theorem b_sincos : ∀ R : ℝ, 0 < R →
    Real.cos (angleC R) = R * Real.sin (angleC R) ∧
    Real.sin (angleC R) * Real.cos (angleC R) = R / (1 + R ^ 2) := by
  intro R hR
  rw [angleC_sin, angleC_cos]
  have hroot : Real.sqrt (1 + R ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  constructor
  · field_simp [hroot]
  · field_simp [hroot]
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + R ^ 2)]

end BallDensity

end
