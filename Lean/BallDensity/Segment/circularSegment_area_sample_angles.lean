import BallDensity.Segment.circularSegment_area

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


theorem circularSegment_area_sample_angles (ρ : ℝ) (hρ : 0 < ρ) :
    volume (circularSegment ρ 0) = 0 ∧
      volume (circularSegment ρ (Real.pi / 2)) =
        ENNReal.ofReal (ρ ^ 2 * (Real.pi / 2)) ∧
      volume (circularSegment ρ (3 * Real.pi / 4)) =
        ENNReal.ofReal (ρ ^ 2 * seg (3 * Real.pi / 4)) ∧
      volume (circularSegment ρ Real.pi) =
        ENNReal.ofReal (ρ ^ 2 * Real.pi) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, le_of_lt Real.pi_pos⟩
  have hhalf : Real.pi / 2 ∈ Set.Icc 0 Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hthree : 3 * Real.pi / 4 ∈ Set.Icc 0 Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hpi : Real.pi ∈ Set.Icc 0 Real.pi := ⟨le_of_lt Real.pi_pos, le_rfl⟩
  exact ⟨by simpa [seg_zero] using circularSegment_area ρ 0 hρ h0,
    by simpa [seg_semicircle] using circularSegment_area ρ (Real.pi / 2) hρ hhalf,
    circularSegment_area ρ (3 * Real.pi / 4) hρ hthree,
    by simpa [seg_pi] using circularSegment_area ρ Real.pi hρ hpi⟩

end BallDensity
end


end
end
end
