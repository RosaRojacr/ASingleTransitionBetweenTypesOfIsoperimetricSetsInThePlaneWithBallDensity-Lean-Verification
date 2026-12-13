import Finish.ArcH1.circlePoint_adjacent_interval_image_union

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- Hausdorff 1-measure is additive across two adjacent closed sweep pieces:
their only overlap is the shared endpoint, which is H1-null. -/
theorem circlePoint_adjacent_interval_h1_add
    (c : Plane) (r s a b d : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1)
    (hab : a ≤ b) (hbd : b ≤ d) (hwidth : d - a < 2 * Real.pi) :
    H1 ((circlePoint c r s '' Set.Icc a b) ∪
        (circlePoint c r s '' Set.Icc b d)) =
      H1 (circlePoint c r s '' Set.Icc a b) +
        H1 (circlePoint c r s '' Set.Icc b d) := by
  let A : Set Plane := circlePoint c r s '' Set.Icc a b
  let B : Set Plane := circlePoint c r s '' Set.Icc b d
  have hcont : Continuous (fun θ : ℝ => circlePoint c r s θ) := by
    unfold circlePoint
    fun_prop
  have hAcompact : IsCompact A := by
    dsimp [A]
    exact isCompact_Icc.image hcont
  have hBcompact : IsCompact B := by
    dsimp [B]
    exact isCompact_Icc.image hcont
  have hinter :
      A ∩ B = {circlePoint c r s b} := by
    dsimp [A, B]
    exact circlePoint_adjacent_interval_inter c r s a b d hr hs hab hbd hwidth
  letI : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure Plane) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (by norm_num)
  have hnull : H1 (A ∩ B) = 0 := by
    rw [hinter]
    simp [H1]
  change H1 (A ∪ B) = H1 A + H1 B
  calc
    H1 (A ∪ B) = H1 (A ∪ B) + H1 (A ∩ B) := by rw [hnull]; simp
    _ = H1 A + H1 B :=
      MeasureTheory.measure_union_add_inter A hBcompact.measurableSet

#print axioms circlePoint_adjacent_interval_image_union
#print axioms circlePoint_adjacent_interval_h1_add

end BallDensity.Finish
end
