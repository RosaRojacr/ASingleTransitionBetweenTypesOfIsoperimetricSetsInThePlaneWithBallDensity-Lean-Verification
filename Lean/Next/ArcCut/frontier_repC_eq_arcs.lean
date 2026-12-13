import Next.ArcCut.frontier_repC_eq_sphere

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The frontier of the C representative is exactly its inner and outer arcs. -/
theorem frontier_repC_eq_arcs (R : ℝ) (hR : 0 < R) :
    frontier (repC R) = CinnerArc R ∪ CouterArc R := by
  rw [frontier_repC_eq_sphere R hR]
  ext x
  change x ∈ Metric.sphere (centerC R) R ↔
    x ∈ CinnerArc R ∪ CouterArc R
  rw [CinnerArc, CouterArc]
  constructor
  · intro hx
    by_cases hclosed : x ∈ Metric.closedBall (0 : Plane) 1
    · exact Or.inl ⟨hx, hclosed⟩
    · right
      refine ⟨hx, ?_⟩
      intro hball
      apply hclosed
      exact Metric.ball_subset_closedBall hball
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
    · exact hx
    · exact hx

#print axioms BallDensity.cos_ge_of_mem_signed_interval
#print axioms BallDensity.frontier_repC_eq_sphere
#print axioms BallDensity.frontier_repC_eq_arcs
#check BallDensity.ContractCheck.targetC099
#check BallDensity.ContractCheck.targetC100

end BallDensity
end
