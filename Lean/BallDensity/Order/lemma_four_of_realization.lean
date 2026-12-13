import BallDensity.Order.crossing_of_realization

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem lemma_four_of_realization (l v : ℝ) (hl : densityParam l) (hv : 0 < v)
    (h : Realizes l) : 2*Real.sqrt (Real.pi*l*v) < profileC l v := by
  obtain ⟨_,c,_,_,_,cp⟩ := profile_area_inverses l hl
  exact strict_of_realization l v _ hl hv (cp v hv) (c v hv.le).2 (h.2 v hv).symm

end BallDensity

end
