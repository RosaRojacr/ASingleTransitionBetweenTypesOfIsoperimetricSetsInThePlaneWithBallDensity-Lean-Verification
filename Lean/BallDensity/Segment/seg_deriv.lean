import Mathlib
import BallDensity.Data.discriminant_positive

noncomputable section

namespace BallDensity

open Set Real
open scoped Topology ENNReal

abbrev SegmentPlane := EuclideanSpace ℝ (Fin 2)

-- C073
 def circularSegment (ρ t : ℝ) : Set SegmentPlane :=
  Metric.closedBall (0 : SegmentPlane) ρ ∩ {x | ρ * Real.cos t ≤ x 0}

-- C074
 def segmentSweep (ρ t : ℝ) : Set SegmentPlane :=
  (fun θ : ℝ =>
    (WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ] : SegmentPlane)) '' Set.Icc (-t) t

-- C076
 theorem seg_deriv : ∀ t : ℝ, HasDerivAt seg (2 * Real.sin t ^ 2) t := by
  intro t
  convert (hasDerivAt_id t).sub
    ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)) using 1
  · rfl
  · nlinarith [Real.sin_sq_add_cos_sq t]

end BallDensity
end
