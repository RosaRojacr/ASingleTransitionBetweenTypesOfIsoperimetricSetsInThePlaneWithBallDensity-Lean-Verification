import Finish.Area.seg_nonneg_of_Icc

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem C130 : ContractCheck.targetC130 := by
  intro l R hl hR
  let μ : Measure Plane := volume
  let U := CpieceUnit R
  let V := CpieceBall R
  have hparts := C126 R hR
  have hVmeas : MeasurableSet V := by
    dsimp [V, CpieceBall, repC]
    change MeasurableSet (Metric.ball (centerC R) R ∩
      {x : Plane | x 0 ≤ CchordAbscissa R})
    exact measurableSet_ball.inter
      (measurableSet_le (by fun_prop) continuous_const.measurable)
  have hnullReal : μ.real (U ∩ V) = 0 := by
    change ((volume : Measure Plane) (CpieceUnit R ∩ CpieceBall R)).toReal = 0
    rw [hparts.2.1]
    simp
  have hLensReal :
      μ.real (unitDisk ∩ repC R) =
        seg (Real.pi / 2 - angleC R) + R ^ 2 * seg (angleC R) := by
    rw [hparts.1]
    have hUfinite : μ U ≠ (⊤ : ENNReal) := by
      rw [hparts.2.2.1]
      exact ENNReal.ofReal_ne_top
    have hVfinite : μ V ≠ (⊤ : ENNReal) := by
      rw [hparts.2.2.2]
      exact ENNReal.ofReal_ne_top
    have hunion := measureReal_union_add_inter₀
      (μ := μ) (s := U) (t := V) hVmeas.nullMeasurableSet hUfinite hVfinite
    have hsum : μ.real (U ∪ V) + μ.real (U ∩ V) =
        μ.real U + μ.real V := by
      simpa [μ] using hunion
    simp [hnullReal] at hsum
    simp only [μ, Measure.real_def] at hsum
    rw [hparts.2.2.1, hparts.2.2.2] at hsum
    have htheta : 0 ≤ Real.pi / 2 - angleC R ∧
        Real.pi / 2 - angleC R ≤ Real.pi := by
      rw [show angleC R = Real.pi / 2 - Real.arctan R by rfl]
      constructor <;> nlinarith [Real.arctan_pos.mpr hR, Real.arctan_lt_pi_div_two R,
        Real.pi_pos]
    have hangle : 0 ≤ angleC R ∧ angleC R ≤ Real.pi := by
      rw [show angleC R = Real.pi / 2 - Real.arctan R by rfl]
      constructor <;> nlinarith [Real.arctan_pos.mpr hR, Real.arctan_lt_pi_div_two R,
        Real.pi_pos]
    have hseg1 : 0 ≤ seg (Real.pi / 2 - angleC R) :=
      seg_nonneg_of_Icc _ ⟨htheta.1, htheta.2⟩
    have hseg2 : 0 ≤ seg (angleC R) :=
      seg_nonneg_of_Icc _ hangle
    have hsum' : μ.real (U ∪ V) =
        seg (Real.pi / 2 - angleC R) + R ^ 2 * seg (angleC R) := by
      simpa [μ, Measure.real_def, ENNReal.toReal_ofReal, hseg1,
        mul_nonneg (sq_nonneg R) hseg2] using hsum
    simpa [μ] using hsum'
  have htotalReal :
      μ.real (repC R) = Real.pi * R ^ 2 := by
    change ((volume : Measure Plane) (Metric.ball (centerC R) R)).toReal =
      Real.pi * R ^ 2
    rw [disk_volume (centerC R) R hR]
    simp [ENNReal.toReal_ofReal, mul_nonneg Real.pi_pos.le (sq_nonneg R)]
  have hrepNeTop : μ (repC R) ≠ (⊤ : ENNReal) := by
    have hf : μ (repC R) < ⊤ := by
      simpa [μ, repC] using disk_volume_finite (centerC R) R hR
    exact ne_of_lt hf
  have hsplitReal :
      μ.real (unitDisk ∩ repC R) + μ.real (repC R \ unitDisk) =
        μ.real (repC R) := by
    simpa [μ, Set.inter_comm] using
      (measureReal_inter_add_sdiff (μ := μ) (s := repC R) (t := unitDisk)
        measurableSet_ball hrepNeTop)
  have hmeas : NullMeasurableSet (repC R) (volume : Measure Plane) := by
    dsimp [repC]
    exact Metric.isOpen_ball.nullMeasurableSet
  have hfinite : (volume : Measure Plane) (repC R) < ⊤ := by
    simpa [repC] using disk_volume_finite (centerC R) R hR
  have hWA := weightedArea_split_finite l (repC R) hl hmeas hfinite
  rw [hWA]
  rw [inter_comm (repC R) unitDisk]
  change l * μ.real (unitDisk ∩ repC R) +
    μ.real (repC R \ unitDisk) = areaC l R
  rw [hLensReal]
  dsimp [areaC]
  have hsplitReal' := hsplitReal
  rw [hLensReal, htotalReal] at hsplitReal'
  linarith

end BallDensity.Finish
end
