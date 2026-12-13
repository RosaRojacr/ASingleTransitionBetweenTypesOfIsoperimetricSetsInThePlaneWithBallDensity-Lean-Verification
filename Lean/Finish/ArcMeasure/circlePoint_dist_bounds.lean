import Finish.ArcMeasure.circlePoint_chord_distance

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- On a signed short arc, the Euclidean chord is bounded by the
previously checked scalar chord estimates. -/
theorem circlePoint_dist_bounds (c : Plane) (r ε θ φ : ℝ)
    (hr : 0 ≤ r) (hε : ε ^ 2 = 1) (hφθ : φ ≤ θ)
    (hangle : θ - φ ≤ Real.pi) :
    (2 / Real.pi) * r * (θ - φ) ≤
        dist (circlePoint c r ε θ) (circlePoint c r ε φ) ∧
      dist (circlePoint c r ε θ) (circlePoint c r ε φ) ≤
        r * (θ - φ) := by
  have hδ : 0 ≤ θ - φ := sub_nonneg.mpr hφθ
  have hsin : 0 ≤ Real.sin ((θ - φ) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [circlePoint_chord_distance c r ε θ φ hε,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) hsin)]
  exact arcMeasure_chord_bounds r (θ - φ) hr hδ hangle

#print axioms circlePoint_dist_bounds

#print axioms circlePoint_chord_distance

#print axioms circlePoint_chord_sq

#print axioms arcMeasure_chord_bounds
#check ContractCheck.targetC116
#check ContractCheck.targetC117
#check ContractCheck.targetC068

end BallDensity.Finish

end
