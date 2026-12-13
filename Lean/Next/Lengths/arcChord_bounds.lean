import Next.Lengths.arcChord_upper

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- Quantitative chord/arc comparison, valid on short circular arcs. -/
theorem arcChord_bounds (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hdπ : d ≤ Real.pi) :
    (2 / Real.pi) * r * d ≤ 2 * r * Real.sin (d / 2) ∧
      2 * r * Real.sin (d / 2) ≤ r * d :=
  ⟨arcChord_lower r d hr hd hdπ, arcChord_upper r d hr hd⟩

#print axioms BallDensity.arcChord_lower
#print axioms BallDensity.arcChord_upper
#print axioms BallDensity.arcChord_bounds

#check BallDensity.ContractCheck.targetC116
#check BallDensity.ContractCheck.targetC117

end BallDensity

end
