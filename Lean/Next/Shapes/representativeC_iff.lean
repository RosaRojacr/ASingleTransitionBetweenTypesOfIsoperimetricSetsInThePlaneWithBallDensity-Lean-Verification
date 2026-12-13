import Next.Shapes.C_contact_law

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Exact characterization of the positive-radius C rotation family. -/
theorem representativeC_iff (E : Set Plane) :
    E ∈ familyC ↔ cmvCshape E := by
  change (∃ R : ℝ, 0 < R ∧ ∃ t : ℝ, E = rot t '' repC R) ↔
    cmvCshape E
  constructor
  · rintro ⟨R, hR, t, rfl⟩
    refine ⟨rot t (centerC R), R, hR,
      rot_contactLaw t (centerC R) R 0 (C_contact_law R hR), ?_⟩
    calc
      rot t '' repC R = rot t '' Metric.ball (centerC R) R := rfl
      _ = Metric.ball (rot t (centerC R)) R := rot_image_ball t _ _
  · rintro ⟨c, R, hR, hLaw, hE⟩
    have hc := contactLaw_zero_center_norm_sqrt c R hLaw
    have hd : 0 < Real.sqrt (1 + R ^ 2) := by positivity
    obtain ⟨t, ht⟩ :=
      rotate_positive_axis c (Real.sqrt (1 + R ^ 2)) hd hc
    have halign : rot t (centerC R) = c := by
      simpa [centerC] using ht
    refine ⟨R, hR, t, ?_⟩
    calc
      E = Metric.ball c R := hE
      _ = Metric.ball (rot t (centerC R)) R := by rw [halign]
      _ = rot t '' Metric.ball (centerC R) R :=
        (rot_image_ball t (centerC R) R).symm
      _ = rot t '' repC R := rfl

end BallDensity
end
