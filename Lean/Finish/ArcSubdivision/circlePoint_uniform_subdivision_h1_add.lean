import Mathlib
import Finish.ArcH1.closedSweep_h1_zero

noncomputable section
namespace BallDensity.Finish

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- Every sufficiently fine uniform subdivision of a shorter-than-full-turn
circle arc gives exact finite additivity of Hausdorff 1-measure. The interval
widths telescope, including the degenerate case `a = b`. -/
theorem circlePoint_uniform_subdivision_h1_add
    (c : Plane) (r s a b δ : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1)
    (hab : a ≤ b) (hwidth : b - a < 2 * Real.pi) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∃ step : ℝ,
      0 ≤ step ∧ step ≤ δ ∧ (N : ℝ) * step = b - a ∧
      a + (N : ℝ) * step = b ∧
      (∀ i ≤ N, a ≤ a + (i : ℝ) * step ∧ a + (i : ℝ) * step ≤ b) ∧
      (∀ i ∈ Finset.range N,
        (a + ((i + 1 : ℕ) : ℝ) * step) - (a + (i : ℝ) * step) = step) ∧
      H1 (circlePoint c r s '' Set.Icc a b) =
        ∑ i ∈ Finset.range N,
          H1 (circlePoint c r s '' Set.Icc
            (a + (i : ℝ) * step) (a + ((i + 1 : ℕ) : ℝ) * step)) ∧
      (∑ i ∈ Finset.range N,
        ((a + ((i + 1 : ℕ) : ℝ) * step) - (a + (i : ℝ) * step))) = b - a := by
  let width : ℝ := b - a
  obtain ⟨N, hNgt⟩ := exists_nat_gt (width / δ)
  have hwidth0 : 0 ≤ width := by dsimp [width]; linarith
  have hquot0 : 0 ≤ width / δ := div_nonneg hwidth0 hδ.le
  have hNpos : 0 < N := by
    by_contra h
    have hNzero : N = 0 := Nat.eq_zero_of_not_pos h
    subst N
    norm_num at hNgt
    linarith
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hNgtR : width / δ < (N : ℝ) := by exact_mod_cast hNgt
  let step : ℝ := width / (N : ℝ)
  let pt : ℕ → ℝ := fun i => a + (i : ℝ) * step
  have hstep0 : 0 ≤ step := div_nonneg hwidth0 hNreal.le
  have hmul : (N : ℝ) * step = width := by
    dsimp [step]
    field_simp
  have hstepδ : step ≤ δ := by
    dsimp [step]
    apply (div_le_iff₀ hNreal).2
    have hscaled : width < δ * (N : ℝ) := by
      have h := (div_lt_iff₀ hδ).mp hNgtR
      nlinarith [h]
    exact hscaled.le
  have hstepWidth : step ≤ width := by
    have hNone : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    nlinarith [hmul]
  have hstepTurn : step < 2 * Real.pi := lt_of_le_of_lt hstepWidth hwidth
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by
    dsimp [pt, width]
    rw [hmul]
    ring
  have hptsucc (i : ℕ) : pt (i + 1) = pt i + step := by
    simp [pt]
    ring
  have hpt_bounds (i : ℕ) (hi : i ≤ N) : a ≤ pt i ∧ pt i ≤ b := by
    have hiR : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    constructor
    · dsimp [pt]
      nlinarith [mul_nonneg (Nat.cast_nonneg i) hstep0]
    · have hle : (i : ℝ) * step ≤ (N : ℝ) * step :=
        mul_le_mul_of_nonneg_right hiR hstep0
      dsimp [pt, width] at *
      rw [hmul] at hle
      linarith
  have hadditivity : ∀ k : ℕ, k ≤ N →
      H1 (circlePoint c r s '' Set.Icc a (pt k)) =
        ∑ i ∈ Finset.range k,
          H1 (circlePoint c r s '' Set.Icc (pt i) (pt (i + 1))) := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [hpt0]
        change Measure.hausdorffMeasure 1
          (circlePoint c r s '' Set.Icc a a) = 0
        exact circlePoint_degenerate_interval_h1 c r s a
    | succ k ih =>
        intro hk
        have hkN : k ≤ N := le_trans (Nat.le_succ k) hk
        have hprev := ih hkN
        have hleft := (hpt_bounds k hkN).1
        have hright : pt k ≤ pt (k + 1) := by
          rw [hptsucc]
          exact le_add_of_nonneg_right hstep0
        have hnextBounds := hpt_bounds (k + 1) hk
        have hlocalWidth : pt (k + 1) - a < 2 * Real.pi :=
          lt_of_le_of_lt (sub_le_sub_right hnextBounds.2 a) hwidth
        have hunion := circlePoint_adjacent_interval_image_union
          c r s a (pt k) (pt (k + 1)) hleft hright
        have hadd := circlePoint_adjacent_interval_h1_add
          c r s a (pt k) (pt (k + 1)) hr hs hleft hright hlocalWidth
        calc
          H1 (circlePoint c r s '' Set.Icc a (pt (k + 1))) =
              H1 ((circlePoint c r s '' Set.Icc a (pt k)) ∪
                (circlePoint c r s '' Set.Icc (pt k) (pt (k + 1)))) := by
                  rw [hunion]
          _ = H1 (circlePoint c r s '' Set.Icc a (pt k)) +
                H1 (circlePoint c r s '' Set.Icc (pt k) (pt (k + 1))) := hadd
          _ = ∑ i ∈ Finset.range (k + 1),
                H1 (circlePoint c r s '' Set.Icc (pt i) (pt (i + 1))) := by
                  rw [hprev]
                  simp [Finset.sum_range_succ]
  have hfinal := hadditivity N le_rfl
  rw [hptN] at hfinal
  have htel :
      (∑ i ∈ Finset.range N, (pt (i + 1) - pt i)) = width := by
    calc
      (∑ i ∈ Finset.range N, (pt (i + 1) - pt i)) =
          ∑ _i ∈ Finset.range N, step := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hptsucc]
            ring
      _ = (N : ℝ) * step := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = width := hmul
  refine ⟨N, hNpos, step, hstep0, hstepδ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmul
  · simpa [pt] using hptN
  · intro i hi
    exact hpt_bounds i hi
  · intro i hi
    push_cast
    ring
  · simpa [pt] using hfinal
  · simpa [pt, width] using htel

#print axioms circlePoint_uniform_subdivision_h1_add

end BallDensity.Finish

end
