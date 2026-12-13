import BallDensity.AngleBase.radiusOfBeta_deriv_at

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem radiusOfBeta_endpoint_deriv : ∀ l : ℝ, densityParam l →
    HasDerivAt (radiusOfBeta l) (-(1 : ℝ) / sineA l)
      (Real.pi - angleA l) := by
  intro l hl
  have ha := angle_constants l hl
  rcases ha with ⟨ha0, ha_lt, hcos, hsin, hs0, hs1⟩
  have hsinEnd : Real.sin (Real.pi - angleA l) = sineA l := by
    rw [Real.sin_pi_sub, hsin]
  have h := radiusOfBeta_deriv_at l (Real.pi - angleA l) hl (by rw [hsinEnd]; exact hs0)
  rw [hsinEnd] at h
  convert h using 1 <;> field_simp

end BallDensity
end
