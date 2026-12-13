import Mathlib
import Finish.ArcH1.closedSweep_h1_zero
import Finish.ArcSharp.closedSweep_h1_exact
import Next.CHalf.C_arcAngles

noncomputable section
namespace BallDensity.Finish

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- Coordinates of the signed circular parametrization. -/
theorem circlePoint_coord0 (c : Plane) (r s θ : ℝ) :
    (circlePoint c r s θ) 0 = c 0 + s * r * Real.cos θ := by
  simp [circlePoint]

end BallDensity.Finish
end
