import uniqueness.Proof.vectorMeasure_eq_of_gradComponents_eq

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- Reduction of C041 to the C035 uniqueness statement. -/
theorem reducedBoundary_of_gradient_of_unique
    (hunique : ∀ (E : Set Plane) (μ ν : PlaneGradient),
      NullMeasurableSet E (volume : Measure Plane) →
      RepresentsGradient E μ → RepresentsGradient E ν → μ = ν)
    (E : Set Plane) (μ : PlaneGradient)
    (hE : NullMeasurableSet E (volume : Measure Plane))
    (hμ : RepresentsGradient E μ) : reducedBoundary E = normalBoundary μ := by
  ext x
  constructor
  · rintro ⟨ν, hν, hx⟩
    have heq : ν = μ := hunique E ν μ hE hν hμ
    simpa [heq] using hx
  · intro hx
    exact ⟨μ, hμ, hx⟩

end BallDensity

end
