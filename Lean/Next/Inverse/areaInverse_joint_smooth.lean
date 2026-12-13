import Next.Inverse.local_area_inverse_gluing

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem areaInverse_joint_smooth : ContractCheck.targetC215 := by
  change
    ContDiffOn ℝ ∞ (Function.uncurry RB) {z | U z} ∧
      ContDiffOn ℝ ∞ (Function.uncurry RC) {z | Upos z}
  constructor
  · apply (ContractCheck.C212).1.contDiffOn_iff.mpr
    intro z hz
    obtain ⟨g, hg, hnear⟩ := local_area_inverse_gluing.1 z hz
    have heq : Function.uncurry RB =ᶠ[𝓝 z] g := by
      filter_upwards [hnear] with w hw
      exact hw.2.2.2.symm
    exact hg.congr_of_eventuallyEq heq
  · apply (ContractCheck.C212).2.contDiffOn_iff.mpr
    intro z hz
    obtain ⟨g, hg, hnear⟩ := local_area_inverse_gluing.2 z hz
    have heq : Function.uncurry RC =ᶠ[𝓝 z] g := by
      filter_upwards [hnear] with w hw
      exact hw.2.2.2.symm
    exact hg.congr_of_eventuallyEq heq

#print axioms areaInverse_joint_smooth
#print axioms local_area_inverse_gluing
#print axioms areaB_radius_partial_invertible
#print axioms areaC_radius_partial_invertible
#print axioms area_equation_radius_deriv_pos
#print axioms area_equation_joint_smooth
end BallDensity

end
