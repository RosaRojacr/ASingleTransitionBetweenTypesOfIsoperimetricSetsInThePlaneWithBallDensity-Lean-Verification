import BallDensity.Common.chain_at

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C185
theorem area_at_perimeter_deriv : ∀ l p : ℝ, densityParam l → p0 l < p → HasDerivAt (fun q => areaB l (rB l q)) (rB l p) p ∧ HasDerivAt (fun q => areaC l (rC l q)) (rC l p) p := by
  intro l p hl hp
  obtain ⟨hb,hc⟩ := inv_continuous l hl
  obtain ⟨eq,_,_,_,pos⟩ := perim_inverse_eq l hl
  obtain ⟨x,y⟩ := pos p hp
  have nx := radius_derivatives l _ hl x
  have ny := radius_derivatives l _ hl y
  have hx := perim_deriv_bounds l _ hl x
  have hy := perim_deriv_bounds l _ hl y
  have h1 := hl.1
  constructor
  · apply chain_at (hb.continuousAt (Ici_mem_nhds hp)) _ _ nx.1.differentiableAt nx.2.2.1
    · filter_upwards [Ici_mem_nhds hp] with q hq using (eq q hq).1
    · exact lt_of_lt_of_le (mul_pos two_pos hx.1) hx.2.2.1
  · apply chain_at (hc.continuousAt (Ici_mem_nhds hp)) _ _ ny.2.1.differentiableAt ny.2.2.2
    · filter_upwards [Ici_mem_nhds hp] with q hq using (eq q hq).2
    · exact lt_trans (by positivity) hy.2.2.2.2.2.1

end BallDensity
end
