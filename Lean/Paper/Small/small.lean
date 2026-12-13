import Paper.Small.diskRealization

namespace BallDensity.Paper


/-- A centered Type A disk realizes each positive volume up to `l * π`. -/
theorem small : ArcGeometry → ContractCheck.targetC232 := by
  intro g l v hl hv hmax
  have hcoeff := mul_pos hl.1 Real.pi_pos
  have hr : Real.sqrt (v / (l * Real.pi)) ≤ 1 :=
    Iff.mpr Real.sqrt_le_one ((div_le_iff₀ hcoeff).mpr (by simpa only [one_mul] using hmax))
  exact ⟨Metric.ball (0 : Plane) (Real.sqrt (v / (l * Real.pi))),
    diskRealization g l v hl hv 0 (Metric.ball_subset_ball hr)⟩

end BallDensity.Paper
