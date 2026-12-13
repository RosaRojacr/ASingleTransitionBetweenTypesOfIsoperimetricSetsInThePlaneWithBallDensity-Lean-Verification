import BallDensity.Segment.seg_strictMono

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal
end BallDensity
noncomputable section
open Set Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity


def sweepPoint (ρ θ : ℝ) : SegmentPlane :=
  (WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ] : SegmentPlane)

theorem sweepPoint_norm (ρ θ : ℝ) (hρ : 0 < ρ) : ‖sweepPoint ρ θ‖ = ρ := by
  have hsquare : ‖sweepPoint ρ θ‖ ^ 2 = ρ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [sweepPoint, Fin.sum_univ_succ]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (sweepPoint ρ θ), hρ]

end BallDensity
end
end
