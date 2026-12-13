import Finish.CGeom.Cchord_section

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- On the C circle, the part inside the closed unit disk is the left half-plane section. -/
theorem CinnerArc_halfplane (R : ℝ) (hR : 0 < R) :
    CinnerArc R = Metric.sphere (centerC R) R ∩
      {x : Plane | x 0 ≤ 1 / Real.sqrt (1 + R ^ 2)} := by
  let d : ℝ := Real.sqrt (1 + R ^ 2)
  let k : ℝ := 1 / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hdsq : d ^ 2 = 1 + R ^ 2 := by
    dsimp [d]
    exact Real.sq_sqrt (by positivity)
  have hcenter0 : (centerC R) 0 = d := by simp [centerC, e1, d]
  have hcenter1 : (centerC R) 1 = 0 := by simp [centerC, e1]
  have hnorm_relation (P : Plane) (hs : P ∈ Metric.sphere (centerC R) R) :
      ‖P‖ ^ 2 = 2 * d * P 0 - 1 := by
    have hdist : ‖P - centerC R‖ = R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hs
    have hsq := congrArg (fun z : ℝ => z ^ 2) hdist
    rw [CHalf_centerC_distSq] at hsq
    dsimp [d] at hsq
    have hcoords := CHalf_normSq_coords P
    rw [hcoords]
    nlinarith [hdsq, hsq]
  have hcut : CinnerArc R = Metric.sphere (centerC R) R ∩
      {x : Plane | x 0 ≤ k} := by
    ext P
    change P ∈ Metric.sphere (centerC R) R ∩
        Metric.closedBall (0 : Plane) 1 ↔
      P ∈ Metric.sphere (centerC R) R ∧ P 0 ≤ k
    constructor
    · rintro ⟨hs, hball⟩
      have hn : ‖P‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hball
      have hnsq : ‖P‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg P, hn]
      have hrel := hnorm_relation P hs
      have hmul : d * P 0 ≤ 1 := by nlinarith [hrel, hnsq]
      exact ⟨hs, (le_div_iff₀ hd).2 (by nlinarith [hmul])⟩
    · rintro ⟨hs, hx⟩
      have hmul : d * P 0 ≤ 1 := by
        have h := (le_div_iff₀ hd).1 hx
        nlinarith [h]
      have hrel := hnorm_relation P hs
      have hnsq : ‖P‖ ^ 2 ≤ 1 := by nlinarith [hrel, hmul]
      have hn : ‖P‖ ≤ 1 := by nlinarith [norm_nonneg P, hnsq]
      exact ⟨hs, by simpa [Metric.mem_closedBall, dist_zero_right] using hn⟩
  simpa [k, d] using hcut

end BallDensity.Finish
end
