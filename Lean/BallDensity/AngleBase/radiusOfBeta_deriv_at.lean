import BallDensity.AngleBase.radiusOfBeta_endpoint_zero

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem radiusOfBeta_deriv_at : ∀ l t : ℝ, densityParam l →
    0 < Real.sin t →
    HasDerivAt (radiusOfBeta l)
      (-(sineA l) / (Real.sin t) ^ 2) t := by
  intro l t hl hst
  have hquot := (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) (ne_of_gt hst)
  have hbase : HasDerivAt (fun x : ℝ => l + sineA l * (Real.cos x / Real.sin x))
      (0 + sineA l * ((-Real.sin t * Real.sin t - Real.cos t * Real.cos t) /
        (Real.sin t) ^ 2)) t := by
    convert (hasDerivAt_const t l).add ((hasDerivAt_const t (sineA l)).mul hquot) using 1
    simp
  have htrig : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hderiv :
      0 + sineA l * ((-Real.sin t * Real.sin t - Real.cos t * Real.cos t) /
        (Real.sin t) ^ 2) = -(sineA l) / (Real.sin t) ^ 2 := by
    have hnum : -Real.sin t * Real.sin t - Real.cos t * Real.cos t = -1 := by
      nlinarith [htrig]
    rw [hnum]
    ring
  have hfinal := hbase.congr_deriv hderiv
  change HasDerivAt (fun x : ℝ => l + sineA l * (Real.cos x / Real.sin x))
    (-(sineA l) / (Real.sin t) ^ 2) t
  exact hfinal

end BallDensity
end
