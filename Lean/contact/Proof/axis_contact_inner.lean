import contact.Proof.axis_contact_set

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

theorem axis_contact_inner {d R k : ℝ} (z : Plane)
    (hz : z ∈ contacts (d • e1) R) (hdnorm : ‖d • e1‖ ^ 2 = d ^ 2)
    (hformula : (1 + R ^ 2 - d ^ 2) / 2 = R * k) :
    inner ℝ z (z - d • e1) = R * k := by
  rcases hz with ⟨hz0, hzd⟩
  have hz_norm : ‖z‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz0
  have hz_sub : ‖z - d • e1‖ = R := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hzd
  have hz_norm_sq : ‖z‖ ^ 2 = 1 := by rw [hz_norm]; norm_num
  have hz_sub_sq : ‖z - d • e1‖ ^ 2 = R ^ 2 := by rw [hz_sub]
  have hsq := norm_sub_sq_real z (d • e1)
  have hinner : inner ℝ z (d • e1) = (1 + d ^ 2 - R ^ 2) / 2 := by
    nlinarith [hsq, hdnorm, hz_norm_sq, hz_sub_sq]
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hz_norm]
  nlinarith [hinner, hformula]

end BallDensity
end
