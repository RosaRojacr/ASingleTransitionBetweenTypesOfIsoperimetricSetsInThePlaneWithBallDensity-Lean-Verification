import Next.Shapes.rot_contacts_image

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The full contact law is invariant under an origin rotation. -/
theorem rot_contactLaw (t : ℝ) (c : Plane) (R k : ℝ)
    (hLaw : contactLaw c R k) : contactLaw (rot t c) R k := by
  rcases hLaw.1 with ⟨u, v, hne, hcontacts⟩
  have hinj : Function.Injective (rot t) := by
    intro a b hab
    have h := congrArg (rot (-t)) hab
    rw [(rotation_geometric t Set.univ).2.1 a,
      (rotation_geometric t Set.univ).2.1 b] at h
    exact h
  constructor
  · refine ⟨rot t u, rot t v, ?_, ?_⟩
    · intro h
      exact hne (hinj h)
    · calc
        contacts (rot t c) R = rot t '' contacts c R :=
          (rot_contacts_image t c R).symm
        _ = rot t '' {u, v} := by rw [hcontacts]
        _ = {rot t u, rot t v} := by simp
  · intro x hx
    have hx' : x ∈ rot t '' contacts c R := by
      rw [rot_contacts_image]
      exact hx
    rcases hx' with ⟨y, hy, rfl⟩
    rw [← rot_sub t y c, rot_inner]
    exact hLaw.2 y hy

end BallDensity
end
