import BallDensity.Segment.sliceFiber_measure

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal
end BallDensity
noncomputable section
open Set Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity
end BallDensity
noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity


-- C082
 theorem circularSegment_slice : ∀ (ρ t : ℝ), 0 < ρ → t ∈ Set.Icc 0 Real.pi →
    (volume (circularSegment ρ t)).toReal =
      ∫ u in (ρ * Real.cos t)..ρ, 2 * Real.sqrt (ρ ^ 2 - u ^ 2) := by
  intro ρ t hρ ht
  let a : ℝ := ρ * Real.cos t
  let K : Set (ℝ × ℝ) := sliceCapCoordinates ρ t
  have hK : MeasurableSet K := sliceCapCoordinates_measurable ρ t
  have haρ : a ≤ ρ := by
    dsimp [a]
    have h := mul_le_mul_of_nonneg_left (Real.cos_le_one t) hρ.le
    simpa using h
  have hlow : -ρ ≤ a := by
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hρ.le]
  have hpre : sliceCoordinates ⁻¹' K = circularSegment ρ t := by
    simpa [K, a] using sliceCoordinate_cap_preimage ρ t hρ
  have hmp : MeasurePreserving sliceCoordinates (volume : Measure SegmentPlane)
      (volume : Measure (ℝ × ℝ)) := sliceCoordinates_measurePreserving
  have hvolume : (volume : Measure SegmentPlane) (circularSegment ρ t) =
      (volume.prod volume) K := by
    calc
      (volume : Measure SegmentPlane) (circularSegment ρ t) =
          (volume : Measure (ℝ × ℝ)) K := by
            rw [← hpre]
            exact hmp.measure_preimage hK.nullMeasurableSet
      _ = (volume.prod volume) K := by rw [Measure.volume_eq_prod ℝ ℝ]
  have hsection (u : ℝ) : (volume : Measure ℝ) (Prod.mk u ⁻¹' K) =
      if u ∈ Set.Icc a ρ then ENNReal.ofReal (2 * Real.sqrt (ρ ^ 2 - u ^ 2)) else 0 := by
    simpa [K, a] using sliceFiber_measure ρ t u hρ hlow
  have hprod : (volume.prod volume) K =
      ∫⁻ u, ENNReal.ofReal (2 * Real.sqrt (ρ ^ 2 - u ^ 2)) ∂volume.restrict (Set.Icc a ρ) := by
    rw [Measure.prod_apply hK]
    calc
      ∫⁻ u, (volume : Measure ℝ) (Prod.mk u ⁻¹' K) ∂volume =
          ∫⁻ u, if u ∈ Set.Icc a ρ then ENNReal.ofReal (2 * Real.sqrt (ρ ^ 2 - u ^ 2)) else 0 ∂volume := by
            apply lintegral_congr
            intro u
            exact hsection u
      _ = ∫⁻ u, (Set.Icc a ρ).indicator
          (fun u => ENNReal.ofReal (2 * Real.sqrt (ρ ^ 2 - u ^ 2))) u ∂volume := by
            apply lintegral_congr
            intro u
            by_cases hu : u ∈ Set.Icc a ρ <;> simp [hu]
      _ = ∫⁻ u in Set.Icc a ρ, ENNReal.ofReal (2 * Real.sqrt (ρ ^ 2 - u ^ 2)) ∂volume := by
            rw [lintegral_indicator measurableSet_Icc]
  have hvolumeL : (volume : Measure SegmentPlane) (circularSegment ρ t) =
      ∫⁻ u in Set.Icc a ρ, ENNReal.ofReal (2 * Real.sqrt (ρ ^ 2 - u ^ 2)) ∂volume := by
    rw [hvolume, hprod]
  let g : ℝ → ℝ := fun u => 2 * Real.sqrt (ρ ^ 2 - u ^ 2)
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc a ρ)] g :=
    Filter.Eventually.of_forall fun _ => by positivity
  have hgmeas : AEStronglyMeasurable g (volume.restrict (Set.Icc a ρ)) :=
    hg.aestronglyMeasurable
  have hconv : (∫ u in Set.Icc a ρ, g u ∂volume) =
      (∫⁻ u in Set.Icc a ρ, ENNReal.ofReal (g u) ∂volume).toReal := by
    simpa [g] using (integral_eq_lintegral_of_nonneg_ae hnonneg hgmeas)
  have hsetAE : Set.Ioc a ρ =ᵐ[volume] Set.Icc a ρ :=
    MeasureTheory.Ioc_ae_eq_Icc' (by simp)
  have hindicator : (Set.Ioc a ρ).indicator g =ᵐ[volume] (Set.Icc a ρ).indicator g := by
    filter_upwards [hsetAE] with u hu
    by_cases h : u ∈ Set.Ioc a ρ
    · have h' : u ∈ Set.Icc a ρ := hu.mp h
      simp [Set.indicator, h, h']
    · have h' : u ∉ Set.Icc a ρ := fun h' => h (hu.mpr h')
      simp [Set.indicator, h, h']
  have hinterval : (∫ u in Set.Ioc a ρ, g u ∂volume) =
      ∫ u in Set.Icc a ρ, g u ∂volume := by
    calc
      ∫ u in Set.Ioc a ρ, g u ∂volume = ∫ u, (Set.Ioc a ρ).indicator g u ∂volume :=
        (integral_indicator measurableSet_Ioc).symm
      _ = ∫ u, (Set.Icc a ρ).indicator g u ∂volume := integral_congr_ae hindicator
      _ = ∫ u in Set.Icc a ρ, g u ∂volume := integral_indicator measurableSet_Icc
  rw [hvolumeL]
  calc
    (∫⁻ u in Set.Icc a ρ, ENNReal.ofReal (2 * Real.sqrt (ρ ^ 2 - u ^ 2)) ∂volume).toReal
        = ∫ u in Set.Icc a ρ, g u ∂volume := hconv.symm
    _ = ∫ u in Set.Ioc a ρ, g u ∂volume := hinterval.symm
    _ = ∫ u in a..ρ, g u ∂volume := (intervalIntegral.integral_of_le haρ).symm

end BallDensity


noncomputable section

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

namespace BallDensity

end BallDensity
end
end
end
end
