import Mathlib
import BallDensity.ContractCheck
import Finish.BArcChord.C099_frontier
import Finish.BSection.BouterArc_halfplane
import Next.CHalf.C_arcAngles

noncomputable section
namespace BallDensity.Finish

open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- The C chord segment is the vertical section of the unit disk. -/
theorem Cchord_section (R : ℝ) (hR : 0 < R) :
    segment ℝ (Ctip R (-1)) (Ctip R 1) =
      Metric.closedBall (0 : Plane) 1 ∩
        {x : Plane | x 0 = 1 / Real.sqrt (1 + R ^ 2)} := by
  let d : ℝ := Real.sqrt (1 + R ^ 2)
  let k : ℝ := 1 / d
  let h : ℝ := R / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hdsq : d ^ 2 = 1 + R ^ 2 := by
    dsimp [d]
    exact Real.sq_sqrt (by positivity)
  have hk : k ^ 2 + h ^ 2 = 1 := by
    dsimp [k, h]
    field_simp [hd.ne']
    nlinarith [hdsq]
  have hm0 : (Ctip R (-1)) 0 = k := by simp [Ctip, k, d]
  have hp0 : (Ctip R 1) 0 = k := by simp [Ctip, k, d]
  have hm1 : (Ctip R (-1)) 1 = -h := by
    simp [Ctip, h, d]
    ring
  have hp1 : (Ctip R 1) 1 = h := by simp [Ctip, h, d]
  have hseg := segment_vertical_section (Ctip R (-1)) (Ctip R 1)
    k h (by dsimp [h]; positivity) hm0 hp0 hm1 hp1
  have hsection : Metric.closedBall (0 : Plane) 1 ∩
      {x : Plane | x 0 = k} =
      {x : Plane | x 0 = k ∧ x 1 ^ 2 ≤ h ^ 2} := by
    ext x
    change (x ∈ Metric.closedBall (0 : Plane) 1 ∧ x 0 = k) ↔
      (x 0 = k ∧ x 1 ^ 2 ≤ h ^ 2)
    constructor
    · rintro ⟨hx, hx0⟩
      have hn : ‖x‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hnsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x, hn]
      have hcoords := CHalf_normSq_coords x
      rw [hcoords, hx0] at hnsq
      exact ⟨hx0, by nlinarith [hnsq, hk]⟩
    · rintro ⟨hx0, hx1⟩
      have hnsq : ‖x‖ ^ 2 ≤ 1 := by
        rw [CHalf_normSq_coords x, hx0]
        nlinarith [hk, hx1]
      have hn : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x, hnsq]
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hn, hx0⟩
  simpa [k, d] using hseg.trans hsection.symm

end BallDensity.Finish
end
