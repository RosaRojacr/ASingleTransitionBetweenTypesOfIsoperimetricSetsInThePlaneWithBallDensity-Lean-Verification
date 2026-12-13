import BallDensity.Common.G_lower_pos

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C199
theorem uniform_radii : ∀ l p : ℝ, densityParam l → p0 l < p → 2*l*(angleA l-sineA l) < perimC l (rC l p)-perimC l (rB l p) ∧ perimC l (rC l p)-perimC l (rB l p) < 2*Real.pi*(rC l p-rB l p) := by
  intro l p hl hp
  obtain ⟨eq,_,_,_,pos⟩ := perim_inverse_eq l hl
  obtain ⟨x,y⟩ := pos p hp
  constructor
  · rw [(eq p hp.le).2]
    exact (sameRadius_gap l _ hl x).1.trans_eq (by rw [(eq p hp.le).1])
  · have hd : DifferentiableOn ℝ (perimC l) (Ioo (rB l p) (rC l p)) := by
      intro r hr
      exact (radius_derivatives l r hl (x.trans hr.1)).2.1.differentiableAt.differentiableWithinAt
    obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope _ (radius_order l p hl hp)
      ((maps_unbounded_continuous l hl).2.2.2.1.mono (fun _ hr => x.le.trans hr.1)) hd
    have ht := (perim_deriv_bounds l z hl (x.trans hz.1)).2.2.2.2.2.2
    rw [h] at ht
    exact (div_lt_iff₀ (sub_pos.mpr (radius_order l p hl hp))).mp ht

end BallDensity
end
