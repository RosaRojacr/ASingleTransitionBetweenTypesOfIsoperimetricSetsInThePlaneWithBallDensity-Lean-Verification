import Next.Shapes.rotated_repB_cmvBshape

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The orthogonal intersection theorem supplies the explicit C contact law. -/
theorem C_contact_law (R : ℝ) (hR : 0 < R) :
    contactLaw (centerC R) R 0 := by
  rcases C_orthogonal R hR with
    ⟨_, _, _, hne, hcontacts, horth⟩
  refine ⟨⟨Ctip R 1, Ctip R (-1), hne, hcontacts⟩, ?_⟩
  intro x hx
  simpa using horth x hx

end BallDensity
end
