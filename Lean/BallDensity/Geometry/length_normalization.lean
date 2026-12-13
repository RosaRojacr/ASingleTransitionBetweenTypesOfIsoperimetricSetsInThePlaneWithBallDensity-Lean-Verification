import BallDensity.Geometry.unit_circle_null

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff



-- C031
 abbrev PlaneGradient := VectorMeasure Plane Plane

-- C032
 def gradComponent (μ : PlaneGradient) (i : Fin 2) : SignedMeasure Plane := VectorMeasure.mapRangeL (EuclideanSpace.proj (𝕜 := ℝ) i) μ

-- C033
 def RepresentsGradient (E : Set Plane) (μ : PlaneGradient) : Prop := μ.variation Set.univ < ⊤ ∧ ∀ (φ : Plane → ℝ), (∀ n : ℕ, ContDiff ℝ n φ) → HasCompactSupport φ → ∀ i : Fin 2, (μ.integral φ (ContinuousLinearMap.lsmul ℝ ℝ)) i = -(∫ x in E, (fderiv ℝ φ x) (EuclideanSpace.single i (1 : ℝ)))

-- C034
 def FinitePerim (E : Set Plane) : Prop := NullMeasurableSet E (volume : Measure Plane) ∧ ∃ μ : PlaneGradient, RepresentsGradient E μ

-- C037
 def normalBoundary (μ : PlaneGradient) : Set Plane := {x | (∀ r : ℝ, 0 < r → 0 < μ.variation (Metric.ball x r)) ∧ ∃ n : Plane, ‖n‖ = 1 ∧ Tendsto (fun r : ℝ => ((μ.variation (Metric.ball x r)).toReal)⁻¹ • μ (Metric.ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 n)}

-- C038
 def reducedBoundary (E : Set Plane) : Set Plane := {x | ∃ μ : PlaneGradient, RepresentsGradient E μ ∧ x ∈ normalBoundary μ}

-- C039
 def H1 : Measure Plane := Measure.hausdorffMeasure 1

-- C040
 theorem length_normalization : ∀ x y : Plane, H1 (segment ℝ x y) = edist x y := by
  intro x y
  exact MeasureTheory.hausdorffMeasure_segment x y

end BallDensity
end
