import BallDensity.Segment.sliceCoordinate_cap_preimage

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


theorem sliceFiber_measure (ρ t u : ℝ) (hρ : 0 < ρ)
    (ha : -ρ ≤ ρ * Real.cos t) :
    (volume : Measure ℝ) (Prod.mk u ⁻¹' sliceCapCoordinates ρ t) =
      if u ∈ Set.Icc (ρ * Real.cos t) ρ then
        ENNReal.ofReal (2 * Real.sqrt (ρ ^ 2 - u ^ 2)) else 0 := by
  classical
  by_cases hu : u ∈ Set.Icc (ρ * Real.cos t) ρ
  · have hlow : -ρ ≤ u := ha.trans hu.1
    have hhigh : u ≤ ρ := hu.2
    have hq : 0 ≤ ρ ^ 2 - u ^ 2 := by nlinarith [sq_nonneg (u + ρ), sq_nonneg (u - ρ)]
    have hroot : Real.sqrt (ρ ^ 2 - u ^ 2) ^ 2 = ρ ^ 2 - u ^ 2 := Real.sq_sqrt hq
    have hinterval (v : ℝ) :
        v ∈ Set.Icc (-Real.sqrt (ρ ^ 2 - u ^ 2)) (Real.sqrt (ρ ^ 2 - u ^ 2)) ↔
          v ^ 2 ≤ ρ ^ 2 - u ^ 2 := by
      constructor
      · intro hv
        have hv' : -Real.sqrt (ρ ^ 2 - u ^ 2) ≤ v ∧
            v ≤ Real.sqrt (ρ ^ 2 - u ^ 2) := by
          simpa only [Set.mem_Icc] using hv
        have habs : |v| ≤ Real.sqrt (ρ ^ 2 - u ^ 2) := abs_le.mpr hv'
        have habsAbs : |v| ≤ |Real.sqrt (ρ ^ 2 - u ^ 2)| := by
          simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using habs
        have hsquare := (sq_le_sq).2 habsAbs
        simpa [sq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hroot] using hsquare
      · intro hv
        have hsquare : v ^ 2 ≤ Real.sqrt (ρ ^ 2 - u ^ 2) ^ 2 := by
          simpa [hroot] using hv
        have habsAbs := (sq_le_sq).1 hsquare
        have habs : |v| ≤ Real.sqrt (ρ ^ 2 - u ^ 2) := by
          simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using habsAbs
        have hv' := abs_le.mp habs
        simpa only [Set.mem_Icc] using hv'
    have hfiber : Prod.mk u ⁻¹' sliceCapCoordinates ρ t =
        Set.Icc (-Real.sqrt (ρ ^ 2 - u ^ 2)) (Real.sqrt (ρ ^ 2 - u ^ 2)) := by
      ext v
      change (u ∈ Set.Icc (ρ * Real.cos t) ρ ∧ v ^ 2 ≤ ρ ^ 2 - u ^ 2) ↔
        v ∈ Set.Icc (-Real.sqrt (ρ ^ 2 - u ^ 2)) (Real.sqrt (ρ ^ 2 - u ^ 2))
      simp [hu, hinterval v]
    rw [hfiber, Real.volume_Icc]
    simp only [if_pos hu]
    congr 1
    ring
  · have hfiber : Prod.mk u ⁻¹' sliceCapCoordinates ρ t = ∅ := by
      ext v
      change (u ∈ Set.Icc (ρ * Real.cos t) ρ ∧ v ^ 2 ≤ ρ ^ 2 - u ^ 2) ↔ False
      simp [hu]
    simp [hfiber, hu]

end BallDensity
end
end
end
