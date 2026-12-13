import BallDensity.Common.area_at_perimeter_deriv

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C186
theorem commonAreaDiff_deriv : ∀ l p : ℝ, densityParam l → p0 l < p → HasDerivAt (commonAreaDiff l) (rB l p-rC l p) p ∧ rB l p-rC l p < 0 := by
  intro l p hl hp
  obtain ⟨a,b⟩ := area_at_perimeter_deriv l p hl hp
  exact ⟨a.sub b, sub_neg.mpr (radius_order l p hl hp)⟩

end BallDensity
end
