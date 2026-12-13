import Finish.CircleH1Exact.circlePoint_semicircle_h1_exact

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval
set_option linter.style.haveILetI false


/-- The sphere has exact circumference: the two semicircles cover it, and
 their two-point intersection is H1-null. -/
theorem circlePoint_sphere_h1_exact
    (c : Plane) (r s : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1) :
    H1 (Metric.sphere c r) = ENNReal.ofReal (2 * r * Real.pi) := by
  let A : Set Plane := circlePoint c r s '' Set.Icc (-Real.pi) 0
  let B : Set Plane := circlePoint c r s '' Set.Icc 0 Real.pi
  have hcont : Continuous (fun θ : ℝ => circlePoint c r s θ) := by
    unfold circlePoint
    fun_prop
  have hAcompact : IsCompact A := by
    dsimp [A]
    exact isCompact_Icc.image hcont
  have hBcompact : IsCompact B := by
    dsimp [B]
    exact isCompact_Icc.image hcont
  have hcover : circlePoint c r s '' Set.Icc (-Real.pi) Real.pi = A ∪ B := by
    dsimp [A, B]
    exact circlePoint_full_turn_semicircle_cover c r s
  have hinter : A ∩ B =
      {circlePoint c r s 0} ∪ {circlePoint c r s Real.pi} := by
    dsimp [A, B]
    exact circlePoint_semicircle_intersection c r s hr hs
  have hdistinct : circlePoint c r s 0 ≠ circlePoint c r s Real.pi := by
    intro h
    have h0 := congrArg (fun p : Plane => p 0) h
    simp [circlePoint] at h0
    have hsne : s ≠ 0 := by nlinarith [hs]
    have hsr : s * r ≠ 0 := mul_ne_zero hsne hr.ne'
    exact hsr (by linarith [h0])
  letI : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure Plane) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (by norm_num)
  have hnull : H1 (A ∩ B) = 0 := by
    have hdisj : Disjoint
        ({circlePoint c r s 0} : Set Plane) {circlePoint c r s Real.pi} := by
      rw [Set.disjoint_left]
      intro p hp0 hppi
      simp only [Set.mem_singleton_iff] at hp0 hppi
      subst p
      exact hdistinct hppi
    rw [hinter]
    rw [MeasureTheory.measure_union hdisj (MeasurableSet.singleton _)]
    simp [H1]
  have hadd : H1 (A ∪ B) = H1 A + H1 B := by
    calc
      H1 (A ∪ B) = H1 (A ∪ B) + H1 (A ∩ B) := by rw [hnull]; simp
      _ = H1 A + H1 B :=
        MeasureTheory.measure_union_add_inter A hBcompact.measurableSet
  have hsemis := circlePoint_semicircle_h1_exact c r s hr hs
  have hrpi : 0 ≤ r * Real.pi := mul_nonneg hr.le Real.pi_pos.le
  calc
    H1 (Metric.sphere c r) =
        H1 (circlePoint c r s '' Set.Icc (-Real.pi) Real.pi) := by
      rw [← circlePoint_full_turn_eq_sphere c r s hr hs]
    _ = H1 (A ∪ B) := by rw [hcover]
    _ = H1 A + H1 B := hadd
    _ = ENNReal.ofReal (r * Real.pi) + ENNReal.ofReal (r * Real.pi) := by
      rw [hsemis.1, hsemis.2]
    _ = ENNReal.ofReal (2 * r * Real.pi) := by
      rw [← ENNReal.ofReal_add hrpi hrpi]
      congr 1
      ring

end BallDensity.Finish
end
