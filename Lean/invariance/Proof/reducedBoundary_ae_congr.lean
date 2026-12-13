import Mathlib
import BallDensity.Geometry.finite_weighted_mass_iff

noncomputable section
namespace BallDensity

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C049
 theorem reducedBoundary_ae_congr : ∀ E F : Set Plane, AEset E F → (FinitePerim E ↔ FinitePerim F) ∧ reducedBoundary E = reducedBoundary F := by
  intro E F hEF
  have hEF : E =ᵐ[volume] F := hEF.mono fun _ hx => propext hx
  have hmeas : NullMeasurableSet E (volume : Measure Plane) ↔ NullMeasurableSet F (volume : Measure Plane) := by
    constructor
    · intro h
      exact h.congr hEF
    · intro h
      exact h.congr hEF.symm
  have hrep (μ : PlaneGradient) : RepresentsGradient E μ ↔ RepresentsGradient F μ := by
    constructor
    · rintro ⟨hvariation, htests⟩
      refine ⟨hvariation, ?_⟩
      intro φ hφ hsupp i
      rw [← setIntegral_congr_set hEF]
      exact htests φ hφ hsupp i
    · rintro ⟨hvariation, htests⟩
      refine ⟨hvariation, ?_⟩
      intro φ hφ hsupp i
      rw [← setIntegral_congr_set hEF.symm]
      exact htests φ hφ hsupp i
  constructor
  · constructor
    · rintro ⟨hnull, μ, hμ⟩
      exact ⟨hmeas.mp hnull, μ, (hrep μ).mp hμ⟩
    · rintro ⟨hnull, μ, hμ⟩
      exact ⟨hmeas.mpr hnull, μ, (hrep μ).mpr hμ⟩
  · ext x
    constructor
    · rintro ⟨μ, hμ, hx⟩
      exact ⟨μ, (hrep μ).mp hμ, hx⟩
    · rintro ⟨μ, hμ, hx⟩
      exact ⟨μ, (hrep μ).mpr hμ, hx⟩

end BallDensity
end
