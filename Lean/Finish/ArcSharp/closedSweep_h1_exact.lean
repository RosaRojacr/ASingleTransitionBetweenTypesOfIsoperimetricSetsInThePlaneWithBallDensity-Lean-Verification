import Finish.ArcSharp.circlePoint_interval_h1_exact

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- Exact Hausdorff length of every signed closed sweep shorter than a
full circle. -/
theorem closedSweep_h1_exact
    (c : Plane) (r s t : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1)
    (ht : 0 ≤ t) (htπ : t < Real.pi) :
    H1 (closedSweep c r s t) = ENNReal.ofReal (2 * r * t) := by
  rw [closedSweep_eq_circlePoint_image]
  calc
    H1 (circlePoint c r s '' Set.Icc (-t) t) =
        ENNReal.ofReal (r * (t - (-t))) :=
      circlePoint_interval_h1_exact c r s (-t) t hr hs (by linarith)
        (by linarith [Real.pi_pos])
    _ = ENNReal.ofReal (2 * r * t) := by congr 1 <;> ring

#print axioms closedSweep_h1_exact



#print axioms closedSweep_eq_circlePoint_image
#print axioms closedSweep_h1_zero_checked

end BallDensity.Finish

end
