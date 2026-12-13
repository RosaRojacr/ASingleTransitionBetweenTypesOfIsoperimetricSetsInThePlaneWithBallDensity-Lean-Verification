import Finish.BArcChord.C112_arc_sweeps

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The B representative's frontier is the union of its two exposed arcs. -/
theorem C099_frontier (l R : ℝ) (hR : 0 < R) :
    frontier (repB l R) = BunitArc l R ∪ BouterArc l R := by
  simpa [BunitArc, BouterArc] using frontier_repB l R hR

#print axioms C099_frontier
#print axioms C112_arc_sweeps
#check ContractCheck.targetC099
#check ContractCheck.targetC111
#check ContractCheck.targetC112

end BallDensity.Finish

end
