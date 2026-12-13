import BallDensity.Common.G_continuous

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C197
theorem lower_C_area : ∀ l : ℝ, densityParam l → areaC l (rC l (p0 l)) < l*Real.pi := by
  intro l hl
  obtain ⟨eq,_,_,hc,_⟩ := perim_inverse_eq l hl
  have h := perimC_sq_gt l _ hl hc
  rw [(eq _ le_rfl).2, p0] at h
  have h1 := hl.1
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * Real.pi * l by positivity)
  unfold p0
  linarith only [h]

end BallDensity
end
