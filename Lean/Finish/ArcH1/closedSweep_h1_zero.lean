import Finish.ArcH1.circlePoint_degenerate_interval_h1

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The zero-angle closed sweep is a singleton and has zero Hausdorff length. -/
theorem closedSweep_h1_zero (c : Plane) (r s : ℝ) :
    H1 (closedSweep c r s 0) = 0 := by
  simpa [H1, closedSweep] using circlePoint_degenerate_interval_h1 c r s 0

#print axioms circlePoint_injective_on_Icc

#print axioms hausdorff_interval_subtype
#print axioms circlePoint_interval_h1_bounds
#print axioms circlePoint_degenerate_interval_h1
#print axioms closedSweep_h1_zero

end BallDensity.Finish

end
