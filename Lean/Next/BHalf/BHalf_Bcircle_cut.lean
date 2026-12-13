import Next.BHalf.BHalf_unit_circle_cut

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Exact closed unit-disk cut on the B circle, with the same chord threshold. -/
theorem BHalf_Bcircle_cut (l R : ℝ) (x : Plane)
    (hl : densityParam l) (hR : 0 < R)
    (hx : x ∈ Metric.sphere (centerB l R) R) :
    (x ∈ Metric.closedBall (0 : Plane) 1 ↔ x 0 ≤ chordX l R) := by
  have hc := BHalf_center_coordinates l R
  have hdiscr := (discriminant_positive l R hl).2
  have hdpos : 0 < Real.sqrt (discr l R) := Real.sqrt_pos.2 hdiscr
  have hthreshold : (1 + (Real.sqrt (discr l R)) ^ 2 - R ^ 2) /
      (2 * Real.sqrt (discr l R)) = chordX l R := by
    rw [Real.sq_sqrt hdiscr.le]
    unfold chordX
    rw [discr]
    field_simp
    <;> ring
  have hcircleNorm : ‖x - centerB l R‖ = R := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have hcircle : (x 0 - Real.sqrt (discr l R)) ^ 2 + x 1 ^ 2 =
      R ^ 2 := by
    have hsq : ‖x - centerB l R‖ ^ 2 = R ^ 2 := by rw [hcircleNorm]
    rw [BHalf_norm_sq (x - centerB l R)] at hsq
    have hx0 : (x - centerB l R) 0 =
        x 0 - Real.sqrt (discr l R) := by simp [hc.1]
    have hx1 : (x - centerB l R) 1 = x 1 := by simp [hc.2]
    rw [hx0, hx1] at hsq
    exact hsq
  have hcut := BHalf_Bcircle_cut_scalar (x 0) (x 1)
    (Real.sqrt (discr l R)) R hdpos hcircle
  rw [hthreshold] at hcut
  have hunit : x ∈ Metric.closedBall (0 : Plane) 1 ↔
      x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [sub_zero]
    constructor
    · intro h
      have hsq := BHalf_norm_sq x
      nlinarith [norm_nonneg x]
    · intro h
      have hsq := BHalf_norm_sq x
      have hnormsq : ‖x‖ ^ 2 ≤ 1 := by rw [hsq]; exact h
      nlinarith [norm_nonneg x]
  rw [hunit]
  exact hcut
#print axioms BHalf_center_coordinates
#print axioms BHalf_norm_sq
#print axioms BHalf_unit_circle_cut_scalar
#print axioms BHalf_Bcircle_cut_scalar
#print axioms BHalf_unit_circle_cut
#print axioms BHalf_Bcircle_cut
#check ContractCheck.targetC099



end BallDensity

end
