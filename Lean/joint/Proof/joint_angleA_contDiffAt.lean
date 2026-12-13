import joint.Proof.joint_scalar_domains

noncomputable section
namespace BallDensity
open scoped ContDiff


-- C213 local checks for the non-polynomial parameter components.
theorem joint_angleA_contDiffAt (l R : ℝ) (hl : densityParam l) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => angleA z.1) (l, R) := by
  rcases hl with ⟨hl0, hl1⟩
  unfold angleA
  apply (Real.contDiffAt_arccos (by linarith) (by linarith)).comp (l, R)
  exact contDiffAt_fst

end BallDensity
end
