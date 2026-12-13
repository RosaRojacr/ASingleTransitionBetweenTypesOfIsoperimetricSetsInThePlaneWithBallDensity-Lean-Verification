import BallDensity.Segment.circularSegment_sweep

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


def sliceCoordinates (x : SegmentPlane) : ℝ × ℝ :=
  (WithLp.ofLp x 0, WithLp.ofLp x 1)

def sliceCapCoordinates (ρ t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (ρ * Real.cos t) ρ ∧ p.2 ^ 2 ≤ ρ ^ 2 - p.1 ^ 2}

theorem sliceCoordinates_measurePreserving :
    MeasurePreserving sliceCoordinates (volume : Measure SegmentPlane) (volume : Measure (ℝ × ℝ)) := by
  convert (volume_preserving_finTwoArrow ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 2)) using 1
  · funext x
    rfl

end BallDensity
end
end
end
