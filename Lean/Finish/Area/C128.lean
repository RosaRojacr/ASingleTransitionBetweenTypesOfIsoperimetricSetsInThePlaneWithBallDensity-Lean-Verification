import Finish.Area.C130

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem C128 : ContractCheck.targetC128 := by
  intro l R hl hR
  let μ : Measure Plane := volume
  let U := BpieceUnit l R
  let V := BpieceBall l R
  let W := V ∩ unitDisk
  have hparts := C125 l R hl hR
  have hVmeas : MeasurableSet V := by
    dsimp [V, BpieceBall]
    exact measurableSet_ball.inter
      (measurableSet_le continuous_const.measurable (by fun_prop))
  have hWmeas : MeasurableSet W := by
    dsimp [W]
    exact hVmeas.inter measurableSet_ball
  have hUsubset : U ⊆ unitDisk := by
    intro x hx
    exact hx.1
  have hUfinite : μ U ≠ (⊤ : ENNReal) := by
    rw [hparts.2.2.1]
    exact ENNReal.ofReal_ne_top
  have hVfinite : μ V ≠ (⊤ : ENNReal) := by
    rw [hparts.2.2.2]
    exact ENNReal.ofReal_ne_top
  have hWfinite : μ W ≠ (⊤ : ENNReal) :=
    measure_ne_top_of_subset inter_subset_left hVfinite
  have hDreal : μ.real unitDisk = Real.pi := by
    change ((volume : Measure Plane) (Metric.ball 0 1)).toReal = Real.pi
    rw [disk_volume 0 1 (by norm_num)]
    simp [ENNReal.toReal_ofReal, Real.pi_pos.le]
  have hDparts : unitDisk = U ∪ W := by
    ext x
    constructor
    · intro hxD
      have hxRep : x ∈ repB l R := by
        simp [repB, hxD]
      rw [hparts.1] at hxRep
      rcases hxRep with hxU | hxV
      · exact Or.inl hxU
      · exact Or.inr ⟨hxV, hxD⟩
    · intro hx
      rcases hx with hxU | hxW
      · exact hUsubset hxU
      · exact hxW.2
  have hzeroUW : μ.real (U ∩ W) = 0 := by
    have hsubset : U ∩ W ⊆ U ∩ V := by
      intro x hx
      exact ⟨hx.1, hx.2.1⟩
    have hzero : μ (U ∩ W) = 0 := by
      simpa [μ] using measure_mono_null hsubset hparts.2.1
    change (μ (U ∩ W)).toReal = 0
    rw [hzero]
    simp
  have hUreal : μ.real U = seg (alpha l R) := by
    change ((volume : Measure Plane) (BpieceUnit l R)).toReal = _
    rw [hparts.2.2.1]
    have hbr : beta l R ∈ Set.Ioc 0 (Real.pi - angleA l) :=
      ((beta_inverse l hl).2.1 R hR.le).2.1
    have ha := (angle_constants l hl).1
    have halpha : alpha l R ∈ Set.Icc 0 Real.pi := by
      dsimp [alpha]
      constructor
      · linarith [hbr.1, ha]
      · linarith [hbr.2]
    have hseg : 0 ≤ seg (alpha l R) :=
      seg_nonneg_of_Icc _ halpha
    simp [ENNReal.toReal_ofReal, hseg]
  have hOverlapReal : μ.real W = Real.pi - seg (alpha l R) := by
    have hunion := measureReal_union_add_inter₀
      (μ := μ) (s := U) (t := W) hWmeas.nullMeasurableSet hUfinite hWfinite
    have hsum : μ.real (U ∪ W) + μ.real (U ∩ W) =
        μ.real U + μ.real W := by
      simpa [μ] using hunion
    rw [← hDparts, hzeroUW, hUreal, hDreal] at hsum
    linarith
  have hbetaRange : beta l R ∈ Set.Ioc 0 (Real.pi - angleA l) :=
    ((beta_inverse l hl).2.1 R hR.le).2.1
  have hpiBeta : Real.pi - beta l R ∈ Set.Icc 0 Real.pi := by
    have ha := (angle_constants l hl).1
    constructor <;> dsimp at * <;> linarith [hbetaRange.1, hbetaRange.2, ha]
  have hcapReal :
      μ.real V = R ^ 2 * seg (Real.pi - beta l R) := by
    change ((volume : Measure Plane) (BpieceBall l R)).toReal = _
    rw [hparts.2.2.2]
    have hseg := seg_nonneg_of_Icc _ hpiBeta
    simp [ENNReal.toReal_ofReal, mul_nonneg (sq_nonneg R) hseg]
  have hVsplit :
      μ.real W + μ.real (V \ unitDisk) = μ.real V := by
    simpa [μ, W] using
      (measureReal_inter_add_sdiff (μ := μ) (s := V) (t := unitDisk)
        measurableSet_ball hVfinite)
  have hOuterSet : repB l R \ unitDisk = V \ unitDisk := by
    rw [hparts.1]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hxU | hxV, hxD⟩
      · exact (hxD (hUsubset hxU)).elim
      · exact ⟨hxV, hxD⟩
    · rintro ⟨hxV, hxD⟩
      exact ⟨Or.inr hxV, hxD⟩
  have hOuterReal :
      μ.real (repB l R \ unitDisk) =
        R ^ 2 * seg (Real.pi - beta l R) - (Real.pi - seg (alpha l R)) := by
    rw [hOuterSet]
    rw [hcapReal, hOverlapReal] at hVsplit
    linarith
  have hInnerSet : repB l R ∩ unitDisk = unitDisk := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, repB]
    constructor
    · rintro ⟨_, hxD⟩
      exact hxD
    · intro hxD
      exact ⟨Or.inl hxD, hxD⟩
  have hInnerReal : μ.real (repB l R ∩ unitDisk) = Real.pi := by
    rw [hInnerSet]
    exact hDreal
  have hmeas : NullMeasurableSet (repB l R) (volume : Measure Plane) := by
    change NullMeasurableSet (unitDisk ∪ Metric.ball (centerB l R) R) _
    exact (measurableSet_ball.union measurableSet_ball).nullMeasurableSet
  have hfinite : (volume : Measure Plane) (repB l R) < ⊤ := by
    have hDfinite := disk_volume_finite (0 : Plane) 1 (by norm_num)
    have hBfinite := disk_volume_finite (centerB l R) R hR
    have hle : (volume : Measure Plane) (repB l R) ≤
        (volume : Measure Plane) unitDisk +
          (volume : Measure Plane) (Metric.ball (centerB l R) R) := by
      change (volume : Measure Plane)
          (unitDisk ∪ Metric.ball (centerB l R) R) ≤ _
      exact measure_union_le _ _
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.2 ⟨hDfinite, hBfinite⟩)
  have hWA := weightedArea_split_finite l (repB l R) hl hmeas hfinite
  rw [hWA]
  change l * μ.real (repB l R ∩ unitDisk) +
    μ.real (repB l R \ unitDisk) = areaB l R
  rw [hInnerReal, hOuterReal]
  dsimp [areaB]
  rw [seg_supp]
  ring

#print axioms C128
#print axioms C130

#print axioms weightedArea_split_finite
#check ContractCheck.targetC128
#check ContractCheck.targetC130

end BallDensity.Finish

end
