import Next.LocalInverse.perimeter_at_area_inverse_joint_smooth

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The profile smoothness contract follows explicitly from C159 by
pointwise congruence on U and Upos; C159 itself is not assumed as a theorem. -/
theorem C159_implies_C216 (h159 : ContractCheck.targetC159) :
    ContractCheck.targetC216 := by
  rcases perimeter_at_area_inverse_joint_smooth with ⟨hB, hC⟩
  change ContDiffOn ℝ ∞ (Function.uncurry profileB) {z | U z} ∧
    ContDiffOn ℝ ∞ (Function.uncurry profileC) {z | Upos z}
  constructor
  · apply hB.congr
    intro z hz
    exact (h159 z.1 hz.1).1 z.2 hz.2.le
  · apply hC.congr
    intro z hz
    exact (h159 z.1 hz.1).2 z.2 hz.2

#print axioms perimeter_at_area_inverse_joint_smooth
#print axioms C159_implies_C216

end BallDensity

end
