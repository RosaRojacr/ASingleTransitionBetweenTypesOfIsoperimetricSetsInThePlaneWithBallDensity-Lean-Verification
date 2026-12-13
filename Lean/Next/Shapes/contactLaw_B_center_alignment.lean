import Next.Shapes.rotate_positive_axis

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000

/-- Every valid B contact center rotates to the model's positive-axis center. -/
theorem contactLaw_B_center_alignment
    (c : Plane) (l R : ℝ) (hl : densityParam l)
    (hLaw : contactLaw c R l) :
    ∃ t : ℝ, rot t (centerB l R) = c := by
  have hdisc := discriminant_positive l R hl
  have hnorm := contactLaw_B_center_norm_sqrt c l R hl hLaw
  have hd : 0 < Real.sqrt (discr l R) := Real.sqrt_pos.2 hdisc.2
  obtain ⟨t, ht⟩ :=
    rotate_positive_axis c (Real.sqrt (discr l R)) hd hnorm
  have hcenter : centerB l R = Real.sqrt (discr l R) • e1 := by
    unfold centerB
    rw [show R ^ 2 + 1 - 2 * l * R = discr l R by
      unfold discr
      ring]
  exact ⟨t, by rw [hcenter]; exact ht⟩

end BallDensity
end
