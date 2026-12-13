import Next.Shapes.frontier_repB

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The two open disks in a positive-radius B representative overlap. -/
theorem repB_isConnected (l R : ℝ) (hl : densityParam l) (hR : 0 < R) :
    IsConnected (repB l R) := by
  rcases (contact_geometry.1 l R hl hR) with ⟨_, hupper, _, _⟩
  have hnormlt : ‖centerB l R‖ < 1 + R := by
    nlinarith [norm_nonneg (centerB l R), hupper]
  have hden : 0 < 1 + R := by linarith
  let z : Plane := (1 / (1 + R)) • centerB l R
  have hz0 : dist z 0 < 1 := by
    rw [dist_eq_norm, sub_zero]
    dsimp [z]
    rw [norm_smul_of_nonneg (by positivity)]
    field_simp [ne_of_gt hden]
    nlinarith [hnormlt]
  have hzdiff : z - centerB l R =
      (-(R / (1 + R))) • centerB l R := by
    dsimp [z]
    calc
      (1 / (1 + R)) • centerB l R - centerB l R =
          (1 / (1 + R)) • centerB l R - 1 • centerB l R := by simp
      _ = (1 / (1 + R) - 1) • centerB l R := by
        simpa using (sub_smul (1 / (1 + R)) (1 : ℝ) (centerB l R)).symm
      _ = (-(R / (1 + R))) • centerB l R := by
        congr 1
        field_simp
        ring
  have hzC : dist z (centerB l R) < R := by
    rw [dist_eq_norm, hzdiff, neg_smul, norm_neg,
      norm_smul_of_nonneg (by positivity)]
    calc
      R / (1 + R) * ‖centerB l R‖ =
          R * ‖centerB l R‖ / (1 + R) := by ring
      _ < R := (div_lt_iff₀ hden).2 (by
        nlinarith [mul_lt_mul_of_pos_left hnormlt hR])
  have hinter : (Metric.ball (0 : Plane) 1 ∩
      Metric.ball (centerB l R) R).Nonempty := by
    exact ⟨z, Metric.mem_ball.mpr (by simpa using hz0),
      Metric.mem_ball.mpr hzC⟩
  have hleft : IsConnected (Metric.ball (0 : Plane) 1) :=
    (convex_ball 0 1).isConnected ⟨0, by simp [Metric.mem_ball]⟩
  have hright : IsConnected (Metric.ball (centerB l R) R) :=
    (convex_ball (centerB l R) R).isConnected
      ⟨centerB l R, Metric.mem_ball_self hR⟩
  simpa [repB, unitDisk] using IsConnected.union hinter hleft hright

end BallDensity
end
