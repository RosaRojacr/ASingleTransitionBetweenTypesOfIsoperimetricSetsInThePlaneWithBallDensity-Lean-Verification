import BallDensity.RayInverse.inv_spec

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem inv_pos {f : ℝ → ℝ} {k x : ℝ} (h : RayEquiv f k)
    (h0 : f 0 = k) (hx : k < x) : 0 < nonnegInv f x := by
  obtain ⟨hr,he⟩ := inv_spec h hx.le
  exact lt_of_le_of_ne hr (by intro e; rw [← e,h0] at he; exact hx.ne he)

end BallDensity
end
