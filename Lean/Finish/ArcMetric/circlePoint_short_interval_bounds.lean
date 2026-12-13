import Finish.ArcMetric.sine_quotient_lower_near_zero

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- On sufficiently short ordered intervals, the circular parameterization has
sharp lower and upper metric constants. -/
theorem circlePoint_short_interval_bounds
    (ε r : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧ 0 < (1 - ε) * r ∧
      ∀ (c : Plane) (s θ φ : ℝ), s ^ 2 = 1 → φ ≤ θ → θ - φ ≤ δ →
        (1 - ε) * r * (θ - φ) ≤
            dist (circlePoint c r s θ) (circlePoint c r s φ) ∧
          dist (circlePoint c r s θ) (circlePoint c r s φ) ≤ r * (θ - φ) := by
  obtain ⟨δ₀, hδ₀, hquot⟩ := sine_quotient_lower_near_zero ε hε0
  let δ := min Real.pi δ₀
  have hδ : 0 < δ := lt_min Real.pi_pos hδ₀
  have hδπ : δ ≤ Real.pi := min_le_left _ _
  have hδδ₀ : δ ≤ δ₀ := min_le_right _ _
  refine ⟨δ, hδ, hδπ, by positivity, ?_⟩
  intro c s θ φ hs hφθ hwidth
  have hdiff : 0 ≤ θ - φ := sub_nonneg.mpr hφθ
  by_cases hzero : θ - φ = 0
  · have hθφ : θ = φ := by linarith
    simp [hθφ]
  · have hdiffpos : 0 < θ - φ := lt_of_le_of_ne hdiff (Ne.symm hzero)
    let x : ℝ := (θ - φ) / 2
    have hxpos : 0 < x := by dsimp [x]; linarith
    have hxδ : x < δ₀ := by dsimp [x]; linarith [hwidth, hδδ₀, hδ]
    have hquotient := hquot x hxpos hxδ
    have hmul : (1 - ε) * x < Real.sin x := (lt_div_iff₀ hxpos).mp hquotient
    have hlower : (1 - ε) * r * (θ - φ) < 2 * r * Real.sin x := by
      calc
        (1 - ε) * r * (θ - φ) = (2 * r) * ((1 - ε) * x) := by dsimp [x]; ring
        _ < (2 * r) * Real.sin x := mul_lt_mul_of_pos_left hmul (by positivity)
    have hsin : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hxpos) (by
        dsimp [x]
        nlinarith [hwidth, hδπ, Real.pi_pos])
    have hchord : dist (circlePoint c r s θ) (circlePoint c r s φ) =
        2 * r * Real.sin x := by
      rw [circlePoint_chord_distance c r s θ φ hs]
      dsimp [x]
      exact abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.le) hsin)
    have hupper : 2 * r * Real.sin x ≤ r * (θ - φ) := by
      calc
        2 * r * Real.sin x ≤ 2 * r * x :=
          mul_le_mul_of_nonneg_left (Real.sin_le (le_of_lt hxpos)) (by positivity)
        _ = r * (θ - φ) := by dsimp [x]; ring
    exact ⟨by rw [hchord]; exact le_of_lt hlower, by rw [hchord]; exact hupper⟩

end BallDensity.Finish
end
