import BallDensity.Segment.sliceCapCoordinates_measurable

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal
end BallDensity
noncomputable section
open Set Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity
end BallDensity
noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity


theorem sliceCoordinate_cap_preimage (ρ t : ℝ) (hρ : 0 < ρ) :
    sliceCoordinates ⁻¹' sliceCapCoordinates ρ t = circularSegment ρ t := by
  ext x
  have hcoord : sliceCoordinates x = (x 0, x 1) := by simp [sliceCoordinates]
  change sliceCoordinates x ∈ sliceCapCoordinates ρ t ↔ x ∈ circularSegment ρ t
  rw [hcoord]
  change (x 0 ∈ Set.Icc (ρ * Real.cos t) ρ ∧ x 1 ^ 2 ≤ ρ ^ 2 - x 0 ^ 2) ↔
    (x ∈ Metric.closedBall (0 : SegmentPlane) ρ ∧ ρ * Real.cos t ≤ x 0)
  have hnormsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ]
  constructor
  · rintro ⟨⟨hcut, hupper⟩, hvertical⟩
    have hsum : (x 0) ^ 2 + (x 1) ^ 2 ≤ ρ ^ 2 := by nlinarith [hvertical]
    have hnorm : ‖x‖ ≤ ρ := by
      apply (sq_le_sq₀ (norm_nonneg x) hρ.le).mp
      nlinarith [hnormsq, hsum]
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, hcut⟩
  · rintro ⟨hball, hcut⟩
    have hnorm : ‖x‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hsum : (x 0) ^ 2 + (x 1) ^ 2 ≤ ρ ^ 2 := by
      have hnormsq' : ‖x‖ ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ (norm_nonneg x) hρ.le).mpr hnorm
      nlinarith [hnormsq, hnormsq']
    have hupper : x 0 ≤ ρ := by
      have hsq : (x 0) ^ 2 ≤ ρ ^ 2 := by nlinarith [hsum, sq_nonneg (x 1)]
      have habs : |x 0| ≤ ρ := by
        simpa [abs_of_nonneg hρ.le] using (sq_le_sq).mp hsq
      exact (le_abs_self (x 0)).trans habs
    exact ⟨⟨hcut, hupper⟩, by nlinarith [hsum]⟩

end BallDensity
end
end
end
