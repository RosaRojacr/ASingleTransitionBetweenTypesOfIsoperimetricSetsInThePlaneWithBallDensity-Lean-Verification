import Next.Lengths.arcChord_lower

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The standard scalar chord expression never exceeds the arc-length parameter. -/
theorem arcChord_upper (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    2 * r * Real.sin (d / 2) ≤ r * d := by
  have hs := Real.sin_le (show 0 ≤ d / 2 by linarith)
  calc
    2 * r * Real.sin (d / 2) ≤ (2 * r) * (d / 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = r * d := by ring

end BallDensity
end
