import Mathlib
import BallDensity.ContractCheck
import Finish.Segments.C126
import Finish.BGeom.C099
import Finish.CGeom.CouterArc_halfplane
import Next.Disk.C_admissible_of_finitePerim

noncomputable section
namespace BallDensity.Finish

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- Split the weighted integral across the unit circle when the representative has
finite measure; finite perimeter is not needed for this measure identity. -/
theorem weightedArea_split_finite (l : ℝ) (E : Set Plane)
    (hl : 0 < l ∧ l < 1) (hE : NullMeasurableSet E (volume : Measure Plane))
    (hfinite : (volume : Measure Plane) E < ⊤) :
    weightedArea l E =
      l * ((volume : Measure Plane) (E ∩ unitDisk)).toReal +
        ((volume : Measure Plane) (E \ unitDisk)).toReal := by
  let D : Set Plane := unitDisk
  have hD : MeasurableSet D := measurableSet_ball
  have hmeas : Measurable (planeDensity l) := by
    apply measurable_const.piecewise
    · exact measurableSet_le measurable_norm measurable_const
    · exact measurable_const
  have hbound : ∀ x : Plane, ‖planeDensity l x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (le_of_lt hl.1) (density_bounds l hl x).1)]
    exact (density_bounds l hl x).2
  have hint : IntegrableOn (planeDensity l) E (volume : Measure Plane) :=
    Measure.integrableOn_of_bounded hfinite.ne hmeas.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hAmeas : NullMeasurableSet (E ∩ D) (volume : Measure Plane) :=
    NullMeasurableSet.inter hE hD.nullMeasurableSet
  have hBmeas : NullMeasurableSet (E \ D) (volume : Measure Plane) :=
    NullMeasurableSet.inter hE hD.nullMeasurableSet.compl
  have hsplit :
      (∫ x in E ∩ D, planeDensity l x ∂(volume : Measure Plane)) +
        ∫ x in E \ D, planeDensity l x ∂(volume : Measure Plane) =
          ∫ x in E, planeDensity l x ∂(volume : Measure Plane) := by
    simpa [D] using (integral_inter_add_sdiff₀ hD.nullMeasurableSet hint)
  have hA : ∫ x in E ∩ D, planeDensity l x ∂(volume : Measure Plane) =
      l * ((volume : Measure Plane) (E ∩ D)).toReal := by
    calc
      _ = ∫ _ in E ∩ D, l ∂(volume : Measure Plane) :=
        setIntegral_congr_fun₀ hAmeas (by
          intro x hx
          have hxD : ‖x‖ ≤ 1 := by
            have hx' := hx.2
            exact le_of_lt (by simpa [D, unitDisk, Metric.mem_ball, dist_zero_right] using hx')
          simp [planeDensity, hxD])
      _ = l * ((volume : Measure Plane) (E ∩ D)).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        ring
  have hSphereAE : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.sphere (0 : Plane) 1 := by
    rw [ae_iff]
    rw [show {x : Plane | ¬ x ∉ Metric.sphere (0 : Plane) 1} = Metric.sphere 0 1 by
      ext x
      simp]
    exact unit_circle_null
  have hB : ∫ x in E \ D, planeDensity l x ∂(volume : Measure Plane) =
      ((volume : Measure Plane) (E \ D)).toReal := by
    calc
      _ = ∫ _ in E \ D, (1 : ℝ) ∂(volume : Measure Plane) :=
        setIntegral_congr_ae₀ hBmeas (by
          filter_upwards [hSphereAE] with x hxSphere
          intro hxB
          have hnorm : ‖x‖ ≠ 1 := by
            simpa [Metric.mem_sphere, dist_zero_right] using hxSphere
          have hnotlt : ¬ ‖x‖ < 1 := by
            simpa [D, unitDisk, Metric.mem_ball, dist_zero_right] using hxB.2
          have hnotle : ¬ ‖x‖ ≤ 1 := by
            intro hle
            exact hnotlt (lt_of_le_of_ne hle hnorm)
          simp [planeDensity, hnotle])
      _ = ((volume : Measure Plane) (E \ D)).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        ring
  unfold weightedArea
  calc
    (∫ x in E, planeDensity l x ∂(volume : Measure Plane)) =
        (∫ x in E ∩ D, planeDensity l x ∂(volume : Measure Plane)) +
          ∫ x in E \ D, planeDensity l x ∂(volume : Measure Plane) := hsplit.symm
    _ = l * ((volume : Measure Plane) (E ∩ unitDisk)).toReal +
          ((volume : Measure Plane) (E \ unitDisk)).toReal := by
      simpa [D] using congrArg₂ (· + ·) hA hB

end BallDensity.Finish
end
