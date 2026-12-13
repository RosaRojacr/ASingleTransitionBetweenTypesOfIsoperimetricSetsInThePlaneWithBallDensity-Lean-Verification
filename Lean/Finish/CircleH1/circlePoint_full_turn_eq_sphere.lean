import Finish.CircleH1.circlePoint_neg_pi_eq_pi

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- A full angular turn parametrizes the entire Euclidean sphere. -/
theorem circlePoint_full_turn_eq_sphere
    (c : Plane) (r s : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1) :
    circlePoint c r s '' Set.Icc (-Real.pi) Real.pi = Metric.sphere c r := by
  ext p
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    change dist (circlePoint c r s θ) c = r
    rw [dist_eq_norm]
    have h0 : (circlePoint c r s θ - c) 0 = s * r * Real.cos θ := by
      simp [circlePoint_coord0]
    have h1 : (circlePoint c r s θ - c) 1 = r * Real.sin θ := by
      simp [circlePoint_coord1]
    have hsq : ‖circlePoint c r s θ - c‖ ^ 2 = r ^ 2 := by
      rw [CHalf_normSq_coords, h0, h1]
      calc
        (s * r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
            r ^ 2 * (s ^ 2 * (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
        _ = r ^ 2 := by rw [hs]; nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (circlePoint c r s θ - c)]
  · intro hp
    have hnorm : ‖p - c‖ = r := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hp
    have hsq : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 := by
      have h := CHalf_normSq_coords (p - c)
      rw [hnorm] at h
      exact h.symm
    let x : ℝ := s * (p 0 - c 0) / r
    let y : ℝ := (p 1 - c 1) / r
    have hcircle : x ^ 2 + y ^ 2 = 1 := by
      dsimp [x, y]
      have hrne : r ≠ 0 := ne_of_gt hr
      field_simp [hrne]
      nlinarith [hsq, hs]
    have hxlo : -1 ≤ x := by nlinarith [sq_nonneg y, hcircle]
    have hθexists :=
      (CHalf_signedTrigArc_iff Real.pi x y (le_of_lt Real.pi_pos) le_rfl hcircle).2
        (by rw [Real.cos_pi]; exact hxlo)
    rcases hθexists with ⟨θ, hθ, hcos, hsin⟩
    have hxmul : r * Real.cos θ = s * (p 0 - c 0) := by
      dsimp [x] at hcos
      field_simp [hr.ne'] at hcos
      nlinarith [hcos]
    have hymul : r * Real.sin θ = p 1 - c 1 := by
      dsimp [y] at hsin
      field_simp [hr.ne'] at hsin
      nlinarith [hsin]
    have hfirst : c 0 + s * r * Real.cos θ = p 0 := by
      calc
        c 0 + s * r * Real.cos θ = c 0 + s * (r * Real.cos θ) := by ring
        _ = c 0 + s * (s * (p 0 - c 0)) := by rw [hxmul]
        _ = p 0 := by
          calc
            c 0 + s * (s * (p 0 - c 0)) =
                c 0 + s ^ 2 * (p 0 - c 0) := by ring
            _ = p 0 := by rw [hs]; ring
    have hsecond : c 1 + r * Real.sin θ = p 1 := by linarith [hymul]
    refine ⟨θ, hθ, ?_⟩
    ext i
    fin_cases i
    · simpa [circlePoint] using hfirst
    · simpa [circlePoint] using hsecond

end BallDensity.Finish
end
