import BallDensity.Common.lower_C_area

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C198
theorem G_lower_pos : ∀ l : ℝ, densityParam l → 0 < commonAreaDiff l (p0 l) := by
  intro l hl
  rw [commonAreaDiff, (perim_inverse_eq l hl).2.2.1, (endpoint_values l hl).1]
  exact sub_pos.mpr (lower_C_area l hl)

end BallDensity
end
