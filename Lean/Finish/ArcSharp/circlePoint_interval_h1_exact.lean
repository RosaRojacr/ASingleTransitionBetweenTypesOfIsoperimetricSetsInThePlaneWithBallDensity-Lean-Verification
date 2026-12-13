import Finish.ArcSharp.circlePoint_interval_h1_scaled_lower

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- Exact Hausdorff 1-measure of an injective circular interval image.
The upper estimate uses constant r; the lower estimate uses (1-ε)r for
each positive ε and approaches the sharp value. -/
theorem circlePoint_interval_h1_exact
    (c : Plane) (r s a b : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1)
    (hab : a ≤ b) (hfull : b - a < 2 * Real.pi) :
    Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) =
      ENNReal.ofReal (r * (b - a)) := by
  have hw : 0 ≤ b - a := sub_nonneg.mpr hab
  have hupperMesh :=
    (circlePoint_interval_h1_mesh_bounds (1 / 2) r (by norm_num) (by norm_num)
      hr c s a b hs hab hfull).1
  have hupper :
      Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) ≤
        ENNReal.ofReal (r * (b - a)) := by
    calc
      Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) ≤
          ENNReal.ofReal r * ENNReal.ofReal (b - a) := hupperMesh
      _ = ENNReal.ofReal (r * (b - a)) := (ENNReal.ofReal_mul hr.le).symm
  have hmeasure :
      Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) ≠
        (∞ : ℝ≥0∞) := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact hupper
  have hlower :
      ENNReal.ofReal (r * (b - a)) ≤
        Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) := by
    by_cases hw0 : b - a = 0
    · have hdeg := circlePoint_degenerate_interval_h1 c r s a
      have hb : b = a := by linarith
      rw [hb, hdeg]
      simp
    · have hwpos : 0 < b - a := lt_of_le_of_ne hw (Ne.symm hw0)
      have hM : 0 < r * (b - a) := mul_pos hr hwpos
      by_contra hnot
      have hgap :
          Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) <
            ENNReal.ofReal (r * (b - a)) := lt_of_not_ge hnot
      have hgapReal :
          (Measure.hausdorffMeasure 1
            (circlePoint c r s '' Set.Icc a b)).toReal < r * (b - a) :=
        ENNReal.toReal_lt_of_lt_ofReal hgap
      have hnonneg :
          0 ≤ (Measure.hausdorffMeasure 1
            (circlePoint c r s '' Set.Icc a b)).toReal :=
        ENNReal.toReal_nonneg
      let ε : ℝ :=
        (r * (b - a) -
          (Measure.hausdorffMeasure 1
            (circlePoint c r s '' Set.Icc a b)).toReal) /
          (2 * (r * (b - a)))
      have hε0 : 0 < ε := by
        dsimp [ε]
        positivity
      have hε1 : ε < 1 := by
        have hden : 0 < 2 * (r * (b - a)) := by positivity
        dsimp [ε]
        apply (div_lt_iff₀ hden).2
        nlinarith [hnonneg, hM]
      have hlowerε := circlePoint_interval_h1_scaled_lower ε r hε0 hε1
        hr c s a b hs hab hfull
      have hlowerReal :=
        (ENNReal.ofReal_le_iff_le_toReal hmeasure).mp hlowerε
      have hεidentity :
          (1 - ε) * (r * (b - a)) =
            (r * (b - a) +
              (Measure.hausdorffMeasure 1
                (circlePoint c r s '' Set.Icc a b)).toReal) / 2 := by
        dsimp [ε]
        have hMne : r * (b - a) ≠ 0 := ne_of_gt hM
        field_simp
        <;> ring
      nlinarith [hlowerReal, hgapReal, hεidentity]
  exact le_antisymm hupper hlower

#print axioms circlePoint_interval_h1_exact

end BallDensity.Finish
end
