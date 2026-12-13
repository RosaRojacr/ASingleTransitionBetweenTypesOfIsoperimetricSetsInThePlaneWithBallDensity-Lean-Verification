import BallDensity.RayInverse.inv_pos

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem inv_cont {f : ℝ → ℝ} {k : ℝ} (h : RayEquiv f k) :
    ContinuousOn (nonnegInv f) (Ici k) := by
  obtain ⟨e,he⟩ := h.2.2
  rw [continuousOn_iff_continuous_domRestrict]
  have eq : (Ici k).domRestrict (nonnegInv f) = fun x => (e.symm x : ℝ) := by
    funext x
    have he' := he (e.symm x)
    rw [e.apply_symm_apply] at he'
    change nonnegInv f x = _
    rw [he', inv_cancel h (e.symm x).property]
  rw [eq]; exact continuous_subtype_val.comp e.symm.continuous

end BallDensity
end
