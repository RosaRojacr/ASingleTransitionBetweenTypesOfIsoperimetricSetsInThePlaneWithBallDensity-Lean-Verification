import Next.Shapes.connected_open_eq_of_same_frontier

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The frontier of a union of open sets consists of their exposed frontiers. -/
theorem frontier_union_of_isOpen
    {A B : Set Plane} (hA : IsOpen A) (hB : IsOpen B) :
    frontier (A ∪ B) = (frontier A \ B) ∪ (frontier B \ A) := by
  rw [IsOpen.frontier_eq (hA.union hB), closure_union,
    hA.frontier_eq, hB.frontier_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  tauto

end BallDensity
end
