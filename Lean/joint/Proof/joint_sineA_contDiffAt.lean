import joint.Proof.joint_angleA_contDiffAt

noncomputable section
namespace BallDensity
open scoped ContDiff


theorem joint_sineA_contDiffAt (l R : ℝ) (hl : densityParam l) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => sineA z.1) (l, R) := by
  have hrad : 0 < 1 - l ^ 2 := (joint_scalar_domains l R hl).2.2.1
  unfold sineA
  apply (Real.contDiffAt_sqrt (n := ∞) (ne_of_gt hrad)).comp (l, R)
  fun_prop

end BallDensity

end
