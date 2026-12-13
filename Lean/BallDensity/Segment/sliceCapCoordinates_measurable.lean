import BallDensity.Segment.sliceCoordinates_measurePreserving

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


theorem sliceCapCoordinates_measurable (ρ t : ℝ) :
    MeasurableSet (sliceCapCoordinates ρ t) := by
  unfold sliceCapCoordinates
  refine (measurableSet_Icc.preimage continuous_fst.measurable).inter ?_
  exact measurableSet_le (continuous_snd.pow 2).measurable
    (continuous_const.sub (continuous_fst.pow 2)).measurable

end BallDensity
end
end
end
