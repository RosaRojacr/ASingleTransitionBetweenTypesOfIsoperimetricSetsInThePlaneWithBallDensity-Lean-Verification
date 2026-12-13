import Finish.ArcMetric.circlePoint_short_interval_bounds

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The sharp local metric estimate for arbitrary pairs whose parameter
distance is at most the chosen interval length. -/
theorem circlePoint_short_metric_bounds
    (ε r : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧ 0 < (1 - ε) * r ∧
      ∀ (c : Plane) (s θ φ : ℝ), s ^ 2 = 1 →
        dist θ φ ≤ δ →
        (1 - ε) * r * dist θ φ ≤
            dist (circlePoint c r s θ) (circlePoint c r s φ) ∧
          dist (circlePoint c r s θ) (circlePoint c r s φ) ≤ r * dist θ φ := by
  obtain ⟨δ, hδ, hδπ, hscale, hord⟩ :=
    circlePoint_short_interval_bounds ε r hε0 hε1 hr
  refine ⟨δ, hδ, hδπ, hscale, ?_⟩
  intro c s θ φ hs hdist
  rcases le_total φ θ with hφθ | hθφ
  · have hreal : dist θ φ = θ - φ := by
      simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hφθ)]
    have hwidth : θ - φ ≤ δ := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hφθ)] using hdist
    obtain ⟨hlower, hupper⟩ := hord c s θ φ hs hφθ hwidth
    constructor
    · simpa [hreal] using hlower
    · simpa [hreal] using hupper
  · have hreal : dist θ φ = φ - θ := by
      simp [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hθφ)]
    have hwidth : φ - θ ≤ δ := by
      simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hθφ)] using hdist
    obtain ⟨hlower, hupper⟩ := hord c s φ θ hs hθφ hwidth
    constructor
    · simpa [hreal, dist_comm] using hlower
    · simpa [hreal, dist_comm] using hupper

end BallDensity.Finish
end
