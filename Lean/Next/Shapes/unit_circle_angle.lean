import Next.Shapes.contactLaw_zero_center_norm_sqrt

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Every point on the real unit circle has an angular parameter. -/
theorem unit_circle_angle (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = x ∧ Real.sin t = y := by
  have hx₁ : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx₂ : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : 1 - x ^ 2 = y ^ 2 := by nlinarith
  have hroot : Real.sqrt (1 - x ^ 2) = |y| := by
    rw [hsq, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, Real.cos_arccos hx₁ hx₂, ?_⟩
    rw [Real.sin_arccos, hroot, abs_of_nonneg hy]
  · have hy' : y < 0 := lt_of_not_ge hy
    refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx₁ hx₂]
    · rw [Real.sin_neg, Real.sin_arccos, hroot, abs_of_neg hy']
      ring

end BallDensity
end
