import Finish.CGeom.CinnerArc_halfplane

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The C circle's exterior arc is the right half-plane section, including the chord endpoints. -/
theorem CouterArc_halfplane (R : ℝ) (hR : 0 < R) :
    CouterArc R = Metric.sphere (centerC R) R ∩
      {x : Plane | 1 / Real.sqrt (1 + R ^ 2) ≤ x 0} := by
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
  have hcut : CouterArc R = Metric.sphere (centerC R) R ∩
      {x : Plane | k ≤ x 0} := by
    ext P
    change P ∈ Metric.sphere (centerC R) R \
        Metric.ball (0 : Plane) 1 ↔
      P ∈ Metric.sphere (centerC R) R ∧ k ≤ P 0
    constructor
    · rintro ⟨hs, hnot⟩
      have hn : 1 ≤ ‖P‖ := by
        by_contra hlt
        apply hnot
        have hball : P ∈ Metric.ball (0 : Plane) 1 := by
          rw [Metric.mem_ball, dist_zero_right]
          exact lt_of_not_ge hlt
        exact hball
      have hnsq : 1 ≤ ‖P‖ ^ 2 := by nlinarith [norm_nonneg P, hn]
      have hrel := hnorm_relation P hs
      have hmul : 1 ≤ d * P 0 := by nlinarith [hrel, hnsq]
      exact ⟨hs, (div_le_iff₀ hd).2 (by nlinarith [hmul])⟩
    · rintro ⟨hs, hx⟩
      have hmul : 1 ≤ d * P 0 := by
        have h := (div_le_iff₀ hd).1 hx
        nlinarith [h]
      have hrel := hnorm_relation P hs
      have hnsq : 1 ≤ ‖P‖ ^ 2 := by nlinarith [hrel, hmul]
      have hn : 1 ≤ ‖P‖ := by nlinarith [norm_nonneg P, hnsq]
      refine ⟨hs, ?_⟩
      intro hball
      have hlt : ‖P‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hball
      linarith
  simpa [k, d] using hcut

#print axioms Cchord_section
#print axioms CinnerArc_halfplane
#print axioms CouterArc_halfplane

end BallDensity.Finish

end
