import BallDensity.Order.scalar_order

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem crossing_of_realization (l : ℝ) (hl : densityParam l) (h : Realizes l) : CrossingOrder l := by
  have hw := (scalar_crossing l hl).1
  have gt := mul_pos hl.1 Real.pi_pos
  refine ⟨hw,?_,?_,?_⟩
  · intro v hv
    rw [h.1 _ hv.le,h.2 _ (gt.trans hv)]
    exact (scalar_order l v hl hv).2.1
  · intro v hv
    rw [h.1 _ hv.1.le,h.2 _ (gt.trans hv.1)]
    exact (scalar_order l v hl hv.1).1.mpr hv.2
  · intro v hv
    have hv' := hw.trans hv
    rw [h.1 _ hv'.le,h.2 _ (gt.trans hv')]
    exact (scalar_order l v hl hv').2.2.mpr hv

end BallDensity
end
