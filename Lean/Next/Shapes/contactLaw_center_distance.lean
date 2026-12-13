import Next.Shapes.contactLaw_zero_center_distance

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000

/-- Any contact law fixes the squared distance of its center from the origin. -/
theorem contactLaw_center_distance
    (c : Plane) (R k : ℝ) (hLaw : contactLaw c R k) :
    ‖c‖ ^ 2 = 1 + R ^ 2 - 2 * R * k := by
  rcases hLaw.1 with ⟨u, v, hne, hcontacts⟩
  have hu : u ∈ contacts c R := by
    rw [hcontacts]
    simp
  exact contact_point_center_distance c u R k hu (hLaw.2 u hu)

end BallDensity
end
