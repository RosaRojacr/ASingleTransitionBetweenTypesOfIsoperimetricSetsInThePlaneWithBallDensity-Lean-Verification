import BallDensity.Common.uniform_radii

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C200
theorem G_deriv_uniform : ∀ l p : ℝ, densityParam l → p0 l < p → deriv (commonAreaDiff l) p < -(l*(angleA l-sineA l)/Real.pi) ∧ -(l*(angleA l-sineA l)/Real.pi) < 0 := by
  intro l p hl hp
  obtain ⟨a,b⟩ := uniform_radii l p hl hp
  rw [(commonAreaDiff_deriv l p hl hp).1.deriv]
  constructor
  · rw [lt_neg, div_lt_iff₀ Real.pi_pos]; linarith only [a,b]
  · exact neg_neg_of_pos (div_pos (angle_gap_pos l hl).2.2 Real.pi_pos)

end BallDensity

end
