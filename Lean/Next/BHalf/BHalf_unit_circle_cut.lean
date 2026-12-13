import Next.BHalf.BHalf_center_coordinates

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000

/-- Exact closed-ball cut on the unit circle, with the B chord threshold. -/
theorem BHalf_unit_circle_cut (l R : ℝ) (x : Plane)
    (hl : densityParam l) (hR : 0 < R)
    (hx : x ∈ Metric.sphere (0 : Plane) 1) :
    (x ∈ Metric.closedBall (centerB l R) R ↔ chordX l R ≤ x 0) := by
  have hc := BHalf_center_coordinates l R
  have hdiscr := (discriminant_positive l R hl).2
  have hdpos : 0 < Real.sqrt (discr l R) := Real.sqrt_pos.2 hdiscr
  have hunit : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have hnorm : ‖x‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hx
    rw [← BHalf_norm_sq x, hnorm]
    norm_num
  have hthreshold : (1 + (Real.sqrt (discr l R)) ^ 2 - R ^ 2) /
      (2 * Real.sqrt (discr l R)) = chordX l R := by
    rw [Real.sq_sqrt hdiscr.le]
    unfold chordX
    rw [discr]
    field_simp
    <;> ring
  have hcut := BHalf_unit_circle_cut_scalar (x 0) (x 1)
    (Real.sqrt (discr l R)) R hdpos hunit
  rw [hthreshold] at hcut
  rw [Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro h
    apply hcut.mp
    have hnorm : ‖x - centerB l R‖ ^ 2 ≤ R ^ 2 := by
      nlinarith [norm_nonneg (x - centerB l R), h]
    have hcoords := BHalf_norm_sq (x - centerB l R)
    have hx0 : (x - centerB l R) 0 =
        x 0 - Real.sqrt (discr l R) := by
      simp [hc.1]
    have hx1 : (x - centerB l R) 1 = x 1 := by
      simp [hc.2]
    rw [hcoords, hx0, hx1] at hnorm
    exact hnorm
  · intro h
    have hsq := hcut.mpr h
    have hcoords := BHalf_norm_sq (x - centerB l R)
    have hx0 : (x - centerB l R) 0 =
        x 0 - Real.sqrt (discr l R) := by
      simp [hc.1]
    have hx1 : (x - centerB l R) 1 = x 1 := by
      simp [hc.2]
    have hdist : ‖x - centerB l R‖ ^ 2 ≤ R ^ 2 := by
      rw [hcoords, hx0, hx1]
      exact hsq
    nlinarith [norm_nonneg (x - centerB l R), hR]

end BallDensity
end
