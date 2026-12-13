import BallDensity.Common.commonAreaDiff_deriv

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem G_continuous (l : ℝ) (hl : densityParam l) : ContinuousOn (commonAreaDiff l) (Ici (p0 l)) := by
  obtain ⟨a,b,_⟩ := maps_unbounded_continuous l hl
  have c := (maps_unbounded_continuous l hl).2.2.1
  obtain ⟨x,y⟩ := inv_continuous l hl
  obtain ⟨_,_,hb,hc,pos⟩ := perim_inverse_eq l hl
  have hm : MapsTo (rB l) (Ici (p0 l)) (Ici 0) ∧ MapsTo (rC l) (Ici (p0 l)) (Ici 0) := by
    constructor
    · intro p hp
      rcases (mem_Ici.mp hp).eq_or_lt with rfl|h
      · exact hb.ge
      · exact (pos p h).1.le
    · intro p hp
      rcases (mem_Ici.mp hp).eq_or_lt with rfl|h
      · exact hc.le
      · exact (pos p h).2.le
  exact (a.comp x hm.1).sub (c.comp y hm.2)

end BallDensity
end
