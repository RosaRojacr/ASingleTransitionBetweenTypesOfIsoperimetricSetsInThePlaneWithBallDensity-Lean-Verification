import contact.Proof.axis_center_norm_sq

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem axis_contact_set {d R x y : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hy : 0 < y)
    (hunit : x ^ 2 + y ^ 2 = 1)
    (hcontact : x * d = (1 + d ^ 2 - R ^ 2) / 2)
    (hsecond : (x - d) ^ 2 + y ^ 2 = R ^ 2) :
    contacts (d • e1) R = {axisPoint x y, axisPoint x (-y)} := by
  ext z
  constructor
  · intro hz
    rcases hz with ⟨hz0, hzd⟩
    have hz_norm : ‖z‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz0
    have hz_sub : ‖z - d • e1‖ = R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hzd
    have hz_sq : z 0 ^ 2 + z 1 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hz_norm
      rw [EuclideanSpace.norm_sq_eq] at h
      simpa [Fin.sum_univ_succ] using h
    have hsub_sq : (z 0 - d) ^ 2 + z 1 ^ 2 = R ^ 2 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hz_sub
      rw [EuclideanSpace.norm_sq_eq] at h
      simpa [e1, Fin.sum_univ_succ] using h
    have hz0x : z 0 = x := by nlinarith [hz_sq, hsub_sq, hcontact]
    have hz1sq : z 1 ^ 2 = y ^ 2 := by nlinarith [hz_sq, hunit, hz0x]
    have hfactor : (z 1 - y) * (z 1 + y) = 0 := by nlinarith [hz1sq]
    rcases mul_eq_zero.mp hfactor with hminus | hplus
    · left
      have hzEq : z = axisPoint x y := by
        ext i
        fin_cases i
        · simp [axisPoint, hz0x]
        · simp [axisPoint]
          linarith
      simpa [hzEq]
    · right
      have hzEq : z = axisPoint x (-y) := by
        ext i
        fin_cases i
        · simp [axisPoint, hz0x]
        · simp [axisPoint]
          linarith
      simpa [hzEq]
  · intro hz
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · subst z
      constructor
      · rw [Metric.mem_sphere, dist_zero_right]
        apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
        rw [axisPoint_norm_sq]
        nlinarith [hunit]
      · rw [Metric.mem_sphere, dist_eq_norm]
        apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
        rw [axisPoint_sub_norm_sq]
        nlinarith [hsecond]
    · subst z
      constructor
      · rw [Metric.mem_sphere, dist_zero_right]
        apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
        rw [axisPoint_norm_sq]
        nlinarith [hunit]
      · rw [Metric.mem_sphere, dist_eq_norm]
        apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
        rw [axisPoint_sub_norm_sq]
        nlinarith [hsecond]

end BallDensity
end
