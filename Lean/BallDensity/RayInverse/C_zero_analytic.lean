import BallDensity.RayInverse.radius_order

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C132
theorem C_zero_analytic : ∀ l : ℝ, densityParam l → areaC l 0 = 0 ∧ perimC l 0 = 0 ∧ Tendsto (areaC l) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ Tendsto (perimC l) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro l hl
  obtain ⟨_,_,a,b,_⟩ := endpoint_values l hl
  obtain ⟨_,_,ca,cb,_⟩ := maps_unbounded_continuous l hl
  refine ⟨a,b,?_,?_⟩
  · simpa [ContinuousWithinAt,a] using (ca 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  · simpa [ContinuousWithinAt,b] using (cb 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self

end BallDensity

end
