import Mathlib
import BallDensity.ContractCheck
import BallDensity.Segment.circularSegment_area_sample_angles
import Finish.BSection.BouterArc_halfplane
import Finish.CGeom.CouterArc_halfplane

noncomputable section
namespace BallDensity.Finish

open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- Planar spheres have zero Lebesgue measure. -/
theorem volume_sphere_zero (c : Plane) (r : ℝ) :
    (volume : Measure Plane) (Metric.sphere c r) = 0 := by
  exact MeasureTheory.Measure.addHaar_sphere (volume : Measure Plane) c r

end BallDensity.Finish
end
