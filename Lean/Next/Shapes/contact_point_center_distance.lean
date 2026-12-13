import Mathlib
import BallDensity.ContractCheck
import Next.BCuts.Bsin_pi_sub
import Next.CCuts.C_tip_angle

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- One circle contact fixes the center distance from its signed inner product. -/
theorem contact_point_center_distance
    (c p : Plane) (R k : ℝ)
    (hp : p ∈ contacts c R)
    (hcontact : inner ℝ p (p - c) = R * k) :
    ‖c‖ ^ 2 = 1 + R ^ 2 - 2 * R * k := by
  have hp0 : ‖p‖ = 1 := by
    have h := hp.1
    simpa [contacts, Metric.mem_sphere, dist_eq_norm] using h
  have hpc : ‖p - c‖ = R := by
    have h := hp.2
    simpa [contacts, Metric.mem_sphere, dist_eq_norm] using h
  have hinner : inner ℝ p c = 1 - R * k := by
    have h := hcontact
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
    rw [hp0] at h
    nlinarith
  have hnorm : ‖p - c‖ ^ 2 = ‖p‖ ^ 2 + ‖c‖ ^ 2 - 2 * inner ℝ p c := by
    rw [norm_sub_sq_real]
    ring
  rw [hpc, hp0, hinner] at hnorm
  nlinarith

end BallDensity
end
