import uniqueness.Proof.gradient_tests_agree

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- Component-measure equality is sufficient to recover the vector measure. -/
theorem vectorMeasure_eq_of_gradComponents_eq (μ ν : PlaneGradient)
    (h : ∀ i : Fin 2, gradComponent μ i = gradComponent ν i) : μ = ν := by
  apply VectorMeasure.ext
  intro s hs
  ext i
  have hi := congrArg (fun σ : SignedMeasure Plane => σ s) (h i)
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (μ s) =
    (EuclideanSpace.proj (𝕜 := ℝ) i) (ν s)
  simpa [gradComponent, VectorMeasure.mapRangeL, VectorMeasure.mapRange,
    EuclideanSpace.proj] using hi

end BallDensity
end
