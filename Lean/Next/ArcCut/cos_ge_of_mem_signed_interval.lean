import Mathlib
import BallDensity.ContractCheck
import Next.Sweeps.Ctip_mem_unitSweep

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- On a signed angular interval, cosine is bounded below by its endpoint value. -/
theorem cos_ge_of_mem_signed_interval {t θ : ℝ}
    (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) (hθ : θ ∈ Set.Icc (-t) t) :
    Real.cos t ≤ Real.cos θ := by
  rcases hθ with ⟨hlo, hhi⟩
  have habs : |θ| ≤ t := abs_le.mpr ⟨hlo, hhi⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) htπ habs
  simpa only [Real.cos_abs] using hc

end BallDensity
end
