import Finish.ArcH1.hausdorff_interval_subtype

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The circular parameterization is injective on every angular interval
whose width is strictly less than one full turn. -/
theorem circlePoint_injective_on_Icc
    (c : Plane) (r s a b : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1)
    (hwidth : b - a < 2 * Real.pi) :
    ∀ θ ∈ Set.Icc a b, ∀ φ ∈ Set.Icc a b,
      circlePoint c r s θ = circlePoint c r s φ → θ = φ := by
  intro θ hθ φ hφ heq
  have hdist : dist (circlePoint c r s θ) (circlePoint c r s φ) = 0 := by
    rw [heq]
    exact dist_self _
  rw [circlePoint_chord_distance c r s θ φ hs] at hdist
  have hsin : Real.sin ((θ - φ) / 2) = 0 := by
    have hmul : (2 * r) * Real.sin ((θ - φ) / 2) = 0 :=
      abs_eq_zero.mp hdist
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hlo : -Real.pi < (θ - φ) / 2 := by
    rcases hθ with ⟨haθ, θb⟩
    rcases hφ with ⟨haφ, φb⟩
    linarith [hwidth, Real.pi_pos]
  have hhi : (θ - φ) / 2 < Real.pi := by
    rcases hθ with ⟨haθ, θb⟩
    rcases hφ with ⟨haφ, φb⟩
    linarith [hwidth]
  have hzero : (θ - φ) / 2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt hlo hhi).mp hsin
  linarith

end BallDensity.Finish
end
