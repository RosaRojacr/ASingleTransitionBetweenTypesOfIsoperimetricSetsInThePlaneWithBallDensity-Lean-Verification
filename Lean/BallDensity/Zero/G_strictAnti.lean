import BallDensity.Zero.crossing_data

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C187
theorem G_strictAnti : ∀ l : ℝ, densityParam l → StrictAntiOn (commonAreaDiff l) (Ici (p0 l)) := by
  intro l hl
  exact (crossing_data l hl).2.1

end BallDensity
end
