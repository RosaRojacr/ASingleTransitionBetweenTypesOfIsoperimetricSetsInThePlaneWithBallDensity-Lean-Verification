import BallDensity.RayInverse.inv_cancel

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem inv_spec {f : ℝ → ℝ} {k x : ℝ} (h : RayEquiv f k) (hx : k ≤ x) :
    0 ≤ nonnegInv f x ∧ f (nonnegInv f x) = x := by
  obtain ⟨r,hr,rfl⟩ := h.1.surjOn (mem_Ici.mpr hx)
  rw [inv_cancel h hr]; exact ⟨hr,rfl⟩

end BallDensity
end
