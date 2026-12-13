import BallDensity.Zero.G_affine_upper

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C202
theorem G_tendsto_atBot : ∀ l : ℝ, densityParam l → Tendsto (commonAreaDiff l) atTop atBot := by
  intro l hl
  have h := div_pos (angle_gap_pos l hl).2.2 Real.pi_pos
  rw [tendsto_atBot]
  intro b
  filter_upwards [eventually_ge_atTop (p0 l), eventually_ge_atTop
    (p0 l + (commonAreaDiff l (p0 l)-b)/(l*(angleA l-sineA l)/Real.pi))] with p hp hq
  have u := (div_le_iff₀ h).mp ((le_sub_iff_add_le').mpr hq)
  linarith only [u, G_affine_upper l p hl hp]

end BallDensity
end
