import BallDensity.RayInverse.inv_continuous

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C183
theorem radius_order : ∀ l p : ℝ, densityParam l → p0 l < p → rB l p < rC l p := by
  intro l p hl hp
  obtain ⟨eq,_,_,_,pos⟩ := perim_inverse_eq l hl
  obtain ⟨x,y⟩ := pos p hp
  obtain ⟨a,b⟩ := sameRadius_gap l _ hl x
  have h := sub_pos.mp (b.trans a)
  apply ((radius_strictMono l hl).2.2.1.lt_iff_lt x.le y.le).mp
  exact h.trans_eq ((eq p hp.le).1.trans (eq p hp.le).2.symm)

end BallDensity
end
