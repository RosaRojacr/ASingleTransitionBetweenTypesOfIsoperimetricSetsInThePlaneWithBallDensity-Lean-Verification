import Next.Shapes.contact_point_center_distance

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The zero-contact law therefore determines the norm of its center. -/
theorem contactLaw_zero_center_distance
    (c : Plane) (R : ℝ) (hLaw : contactLaw c R 0) :
    ‖c‖ ^ 2 = 1 + R ^ 2 := by
  rcases hLaw.1 with ⟨u, v, hne, hcontacts⟩
  have hu : u ∈ contacts c R := by
    rw [hcontacts]
    simp
  simpa using contact_point_center_distance c u R 0 hu (hLaw.2 u hu)

end BallDensity
end
