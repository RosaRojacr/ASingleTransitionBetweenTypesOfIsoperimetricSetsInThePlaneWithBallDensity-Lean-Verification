import BallDensity.AngleBase.radiusOfBeta_endpoint_deriv

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C108
 theorem beta_branches : ∀ l : ℝ, densityParam l → (∀ R : ℝ, 0 ≤ R → R < l → Real.pi / 2 < beta l R) ∧ beta l l = Real.pi / 2 ∧ (∀ R : ℝ, l < R → beta l R = Real.arctan (sineA l / (R - l))) := by
  intro l hl
  have hs := (angle_constants l hl).2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro R hR0 hRl
    unfold beta
    have harg : (R - l) / sineA l < 0 := div_neg_of_neg_of_pos (by linarith) hs
    have hatan : Real.arctan ((R - l) / sineA l) < 0 := Real.arctan_lt_zero.mpr harg
    linarith
  · unfold beta
    simp
  · intro R hRl
    unfold beta
    have hx : 0 < (R - l) / sineA l := div_pos (by linarith) hs
    have hinv := Real.arctan_inv_of_pos hx
    have harg : ((R - l) / sineA l)⁻¹ = sineA l / (R - l) := by
      field_simp
    rw [← hinv, harg]

end BallDensity

end
