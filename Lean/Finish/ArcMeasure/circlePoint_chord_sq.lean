import Finish.ArcMeasure.arcMeasure_chord_bounds

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- Exact Euclidean chord distance, squared, for the signed circular parameterization. -/
theorem circlePoint_chord_sq (c : Plane) (r ε θ φ : ℝ) (hε : ε ^ 2 = 1) :
    ‖circlePoint c r ε θ - circlePoint c r ε φ‖ ^ 2 =
      (2 * r * Real.sin ((θ - φ) / 2)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ]
  simp [circlePoint]
  have hc : Real.cos θ - Real.cos φ =
      -2 * Real.sin ((θ + φ) / 2) * Real.sin ((θ - φ) / 2) := by
    rw [Real.cos_sub_cos]
  have hs : Real.sin θ - Real.sin φ =
      2 * Real.sin ((θ - φ) / 2) * Real.cos ((θ + φ) / 2) := by
    rw [Real.sin_sub_sin]
  rw [show ε * r * Real.cos θ - ε * r * Real.cos φ =
      ε * r * (Real.cos θ - Real.cos φ) by ring,
    show r * Real.sin θ - r * Real.sin φ =
      r * (Real.sin θ - Real.sin φ) by ring]
  rw [hc, hs]
  calc
    _ = (2 * r * Real.sin ((θ - φ) / 2)) ^ 2 *
        (ε ^ 2 * Real.sin ((θ + φ) / 2) ^ 2 +
          Real.cos ((θ + φ) / 2) ^ 2) := by ring
    _ = (2 * r * Real.sin ((θ - φ) / 2)) ^ 2 := by
      rw [hε]
      simp only [one_mul]
      rw [Real.sin_sq_add_cos_sq]
      ring

end BallDensity.Finish
end
