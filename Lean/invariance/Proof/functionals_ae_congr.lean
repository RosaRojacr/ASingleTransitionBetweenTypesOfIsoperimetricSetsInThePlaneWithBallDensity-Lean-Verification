import invariance.Proof.reducedBoundary_ae_congr

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C050
 theorem functionals_ae_congr : ∀ (l : ℝ) (E F : Set Plane), AEset E F → (admissible E ↔ admissible F) ∧ weightedArea l E = weightedArea l F ∧ weightedPerimeter l E = weightedPerimeter l F := by
  intro l E F hEF
  have hfinite : FinitePerim E ↔ FinitePerim F :=
    (reducedBoundary_ae_congr E F hEF).1
  have hboundary : reducedBoundary E = reducedBoundary F :=
    (reducedBoundary_ae_congr E F hEF).2
  have hEF : E =ᵐ[volume] F := hEF.mono fun _ hx => propext hx
  have hmeasure : (volume : Measure Plane) E = (volume : Measure Plane) F := measure_congr hEF
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hperim, hvolume⟩
      exact ⟨hfinite.mp hperim, by simpa [hmeasure] using hvolume⟩
    · rintro ⟨hperim, hvolume⟩
      exact ⟨hfinite.mpr hperim, by simpa [hmeasure] using hvolume⟩
  · unfold weightedArea
    exact setIntegral_congr_set hEF
  · unfold weightedPerimeter
    rw [hboundary]

end BallDensity

end
