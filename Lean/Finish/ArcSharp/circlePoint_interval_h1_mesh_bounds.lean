import Finish.ArcSharp.circlePoint_uniform_interval_h1_bounds

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- Finite additivity transfers the uniform local metric comparisons to an
arbitrary interval shorter than a full turn. -/
theorem circlePoint_interval_h1_mesh_bounds
    (ε r : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hr : 0 < r)
    (c : Plane) (s a b : ℝ) (hs : s ^ 2 = 1)
    (hab : a ≤ b) (hfull : b - a < 2 * Real.pi) :
    Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) ≤
        ENNReal.ofReal r * ENNReal.ofReal (b - a) ∧
      ENNReal.ofReal (b - a) ≤
        ENNReal.ofNNReal ((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹) ^
            (1 : ℝ) *
          Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) := by
  obtain ⟨δ, hδ, -, hlocal⟩ :=
    circlePoint_uniform_interval_h1_bounds ε r hε0 hε1 hr c s hs
  obtain ⟨N, hN, step, hstep0, hstepδ, hmul, hptN, hptBounds, hsteps,
      hadd, htel⟩ :=
    circlePoint_uniform_subdivision_h1_add c r s a b δ hr hs hab hfull hδ
  let pt : ℕ → ℝ := fun i => a + (i : ℝ) * step
  have hpt (i : ℕ) : pt i = a + (i : ℝ) * step := rfl
  have hpiece (i : ℕ) (hi : i ∈ Finset.range N) :
      Measure.hausdorffMeasure 1
          (circlePoint c r s '' Set.Icc (pt i) (pt (i + 1))) ≤
            (r.toNNReal : ℝ≥0∞) ^ (1 : ℝ) *
              ENNReal.ofReal (pt (i + 1) - pt i) ∧
        ENNReal.ofReal (pt (i + 1) - pt i) ≤
          ENNReal.ofNNReal ((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹) ^
              (1 : ℝ) *
            Measure.hausdorffMeasure 1
              (circlePoint c r s '' Set.Icc (pt i) (pt (i + 1))) := by
    have hiN : i < N := Finset.mem_range.mp hi
    have hi1N : i + 1 ≤ N := Nat.succ_le_iff.mpr hiN
    have hai : a ≤ pt i := (hptBounds i (Nat.le_of_lt hiN)).1
    have hbi : pt i ≤ b := (hptBounds i (Nat.le_of_lt hiN)).2
    have hai1 : a ≤ pt (i + 1) := (hptBounds (i + 1) hi1N).1
    have hbi1 : pt (i + 1) ≤ b := (hptBounds (i + 1) hi1N).2
    have hlocalWidth : pt (i + 1) - pt i ≤ δ := by
      rw [hsteps i hi]
      exact hstepδ
    have hstepEq : pt (i + 1) - pt i = step := by
      simpa [pt] using hsteps i hi
    have horder : pt i ≤ pt (i + 1) := by
      linarith [hstep0]
    exact hlocal (pt i) (pt (i + 1)) horder hlocalWidth
  have hpieceWidth (i : ℕ) (hi : i ∈ Finset.range N) :
      0 ≤ pt (i + 1) - pt i := by
    have hiN : i < N := Finset.mem_range.mp hi
    have hi1N : i + 1 ≤ N := Nat.succ_le_iff.mpr hiN
    have hstepEq : pt (i + 1) - pt i = step := by
      simpa [pt] using hsteps i hi
    linarith [hstep0]
  have hupperCoeff :
      (r.toNNReal : ℝ≥0∞) ^ (1 : ℝ) = ENNReal.ofReal r := by
    simp [ENNReal.ofNNReal_toNNReal, ENNReal.rpow_one]
  have hupper :
      Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) ≤
        ENNReal.ofReal r * ENNReal.ofReal (b - a) := by
    change H1 (circlePoint c r s '' Set.Icc a b) ≤
      ENNReal.ofReal r * ENNReal.ofReal (b - a)
    rw [hadd]
    calc
      (∑ i ∈ Finset.range N,
          Measure.hausdorffMeasure 1
            (circlePoint c r s '' Set.Icc (pt i) (pt (i + 1)))) ≤
        ∑ i ∈ Finset.range N,
          (ENNReal.ofReal r *
            ENNReal.ofReal (pt (i + 1) - pt i)) := by
              apply Finset.sum_le_sum
              intro i hi
              simpa [hupperCoeff] using (hpiece i hi).1
      _ = ENNReal.ofReal r *
          ∑ i ∈ Finset.range N,
            ENNReal.ofReal (pt (i + 1) - pt i) := by
              rw [← Finset.mul_sum]
      _ = ENNReal.ofReal r *
          ENNReal.ofReal
            (∑ i ∈ Finset.range N, (pt (i + 1) - pt i)) := by
              congr 1
              symm
              apply ENNReal.ofReal_sum_of_nonneg
              intro i hi
              exact hpieceWidth i hi
      _ = ENNReal.ofReal r * ENNReal.ofReal (b - a) := by rw [htel]
  have hlower :
      ENNReal.ofReal (b - a) ≤
        ENNReal.ofNNReal ((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹) ^
            (1 : ℝ) *
          Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) := by
    change ENNReal.ofReal (b - a) ≤
      ENNReal.ofNNReal ((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹) ^
          (1 : ℝ) *
        H1 (circlePoint c r s '' Set.Icc a b)
    rw [hadd]
    calc
      ENNReal.ofReal (b - a) =
        ∑ i ∈ Finset.range N,
          ENNReal.ofReal (pt (i + 1) - pt i) := by
            rw [← ENNReal.ofReal_sum_of_nonneg]
            · rw [htel]
            · intro i hi
              exact hpieceWidth i hi
      _ ≤ ∑ i ∈ Finset.range N,
          (ENNReal.ofNNReal ((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹) ^
              (1 : ℝ) *
            Measure.hausdorffMeasure 1
              (circlePoint c r s '' Set.Icc (pt i) (pt (i + 1)))) := by
                apply Finset.sum_le_sum
                intro i hi
                exact (hpiece i hi).2
      _ = ENNReal.ofNNReal ((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹) ^
            (1 : ℝ) *
          ∑ i ∈ Finset.range N,
            Measure.hausdorffMeasure 1
              (circlePoint c r s '' Set.Icc (pt i) (pt (i + 1))) := by
                rw [← Finset.mul_sum]
  exact ⟨hupper, hlower⟩

end BallDensity.Finish
end
