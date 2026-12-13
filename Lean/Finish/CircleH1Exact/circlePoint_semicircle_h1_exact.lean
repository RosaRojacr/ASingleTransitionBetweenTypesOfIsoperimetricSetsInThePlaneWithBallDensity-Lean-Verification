import Mathlib
import Finish.ArcSharp.closedSweep_h1_exact
import Finish.CircleH1.circlePoint_semicircle_intersection

noncomputable section
namespace BallDensity.Finish

open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval
set_option linter.style.haveILetI false

/-- Exact H1 length of each of the two closed semicircle parametrizations. -/
theorem circlePoint_semicircle_h1_exact
    (c : Plane) (r s : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1) :
    H1 (circlePoint c r s '' Set.Icc (-Real.pi) 0) = ENNReal.ofReal (r * Real.pi) ∧
    H1 (circlePoint c r s '' Set.Icc 0 Real.pi) = ENNReal.ofReal (r * Real.pi) := by
  constructor
  · have h := circlePoint_interval_h1_exact c r s (-Real.pi) 0 hr hs
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    simpa [H1] using h
  · have h := circlePoint_interval_h1_exact c r s 0 Real.pi hr hs
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    simpa [H1] using h

end BallDensity.Finish
end
