import BallDensity.Segment.circularSegment_area_interval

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
end BallDensity
noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity


theorem circularSegment_area : ∀ (ρ t : ℝ), 0 < ρ → t ∈ Set.Icc 0 Real.pi →
    volume (circularSegment ρ t) = ENNReal.ofReal (ρ ^ 2 * seg t) := by
  intro ρ t hρ ht
  have hslice := circularSegment_slice ρ t hρ ht
  have hreal := hslice.trans (circularSegment_area_interval ρ t hρ ht)
  have hfinite : volume (circularSegment ρ t) < ⊤ := by
    apply (measure_mono Set.inter_subset_left).trans_lt
    exact MeasureTheory.measure_closedBall_lt_top
  calc
    volume (circularSegment ρ t) = ENNReal.ofReal (volume (circularSegment ρ t)).toReal :=
      (ENNReal.ofReal_toReal hfinite.ne).symm
    _ = ENNReal.ofReal (ρ ^ 2 * seg t) := congrArg ENNReal.ofReal hreal

end BallDensity
end
end
end
end
