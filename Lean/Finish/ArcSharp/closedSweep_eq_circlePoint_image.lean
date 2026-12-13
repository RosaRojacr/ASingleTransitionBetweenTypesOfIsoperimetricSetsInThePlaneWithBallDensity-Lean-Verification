import Mathlib
import Finish.ArcSubdivision.circlePoint_uniform_subdivision_h1_add

noncomputable section
namespace BallDensity.Finish

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- The signed closed sweep is the image of its defining angular interval.
This identifies the interval-image formula needed for positive-angle length. -/
theorem closedSweep_eq_circlePoint_image (c : Plane) (r s t : ℝ) :
    closedSweep c r s t = circlePoint c r s '' Set.Icc (-t) t := rfl

end BallDensity.Finish
end
