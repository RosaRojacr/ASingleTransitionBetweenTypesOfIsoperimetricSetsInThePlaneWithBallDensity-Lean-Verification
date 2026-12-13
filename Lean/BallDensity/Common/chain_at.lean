import Mathlib
import BallDensity.RayInverse.C_zero_analytic

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

theorem chain_at {f g a : ℝ → ℝ} {p : ℝ}
    (hc : ContinuousAt g p) (he : ∀ᶠ q in 𝓝 p, f (g q) = q)
    (hp : 0 < deriv f (g p)) (hf : DifferentiableAt ℝ f (g p))
    (ha : HasDerivAt a (g p * deriv f (g p)) (g p)) :
    HasDerivAt (fun q => a (g q)) (g p) p := by
  have h := ha.comp p (HasDerivAt.of_local_left_inverse hc hf.hasDerivAt hp.ne' he)
  rwa [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one] at h

end BallDensity
end
