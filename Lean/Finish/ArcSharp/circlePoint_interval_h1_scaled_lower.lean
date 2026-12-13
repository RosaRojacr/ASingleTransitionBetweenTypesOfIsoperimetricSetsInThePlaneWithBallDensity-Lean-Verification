import Finish.ArcSharp.circlePoint_interval_h1_mesh_bounds

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The additive lower mesh bound, rescaled back from the inverse
anti-Lipschitz constant. -/
theorem circlePoint_interval_h1_scaled_lower
    (ε r : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hr : 0 < r)
    (c : Plane) (s a b : ℝ) (hs : s ^ 2 = 1)
    (hab : a ≤ b) (hfull : b - a < 2 * Real.pi) :
    ENNReal.ofReal ((1 - ε) * r * (b - a)) ≤
      Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) := by
  let K : ℝ := (1 - ε) * r
  let k : ℝ≥0 := ⟨K, by dsimp [K]; positivity⟩
  have hK : 0 < K := by dsimp [K]; positivity
  have hmesh := circlePoint_interval_h1_mesh_bounds ε r hε0 hε1 hr
    c s a b hs hab hfull
  have hupper := hmesh.1
  have hlower := hmesh.2
  have hmeasure : Measure.hausdorffMeasure 1
      (circlePoint c r s '' Set.Icc a b) ≠ (∞ : ℝ≥0∞) := by
    apply ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    exact hupper
  have hk : k = Real.toNNReal K := by
    apply Subtype.ext
    simp [k, K, Real.toNNReal, max_eq_left hK.le]
  have hkinv : k⁻¹ = Real.toNNReal (K⁻¹) := by
    rw [hk, Real.toNNReal_inv]
  have hcoeff :
      ENNReal.ofNNReal (k⁻¹) ^ (1 : ℝ) = ENNReal.ofReal (K⁻¹) := by
    rw [ENNReal.rpow_one, hkinv, ENNReal.ofNNReal_toNNReal]
  have hprod :
      ENNReal.ofNNReal (k⁻¹) ^
          (1 : ℝ) *
        Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) ≠ (∞ : ℝ≥0∞) := by
    rw [hcoeff]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmeasure
  have hreal :=
    (ENNReal.ofReal_le_iff_le_toReal hprod).mp hlower
  have hreal' : b - a ≤ K⁻¹ *
      (Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b)).toReal := by
    simpa [hcoeff, ENNReal.toReal_mul, ENNReal.toReal_ofReal,
      inv_nonneg.mpr hK.le] using hreal
  have hscaled : K * (b - a) ≤
      (Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b)).toReal := by
    calc
      K * (b - a) ≤ K * (K⁻¹ *
          (Measure.hausdorffMeasure 1
            (circlePoint c r s '' Set.Icc a b)).toReal) :=
        mul_le_mul_of_nonneg_left hreal' hK.le
      _ = (Measure.hausdorffMeasure 1
            (circlePoint c r s '' Set.Icc a b)).toReal := by
              rw [← mul_assoc, show K * K⁻¹ = 1 by field_simp, one_mul]
  rw [ENNReal.ofReal_le_iff_le_toReal hmeasure]
  simpa [K] using hscaled

#print axioms circlePoint_interval_h1_scaled_lower

#print axioms circlePoint_interval_h1_mesh_bounds

end BallDensity.Finish
end
