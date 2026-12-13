import BallDensity.Geometry.length_normalization

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C044
 def admissible (E : Set Plane) : Prop := FinitePerim E ∧ (volume : Measure Plane) E < ⊤

-- C045
 def weightedArea (l : ℝ) (E : Set Plane) : ℝ := ∫ x in E, planeDensity l x ∂(volume : Measure Plane)

-- C046
 def weightedPerimeter (l : ℝ) (E : Set Plane) : ℝ := ∫ x in reducedBoundary E, planeDensity l x ∂H1

-- C055
 def values (l v : ℝ) (F : Set (Set Plane)) : Set ℝ := {p | ∃ E ∈ F, admissible E ∧ weightedArea l E = v ∧ weightedPerimeter l E = p}

-- C056
 def profileB (l v : ℝ) : ℝ := sInf (values l v (familyB l))

-- C057
 def profileC (l v : ℝ) : ℝ := sInf (values l v familyC)

-- C058
 def isopProfile (l v : ℝ) : ℝ := sInf (values l v Set.univ)

-- C059
 def minimizer (l v : ℝ) (E : Set Plane) : Prop := admissible E ∧ weightedArea l E = v ∧ weightedPerimeter l E = isopProfile l v

-- C060
 theorem valueSet_bddBelow : ∀ (l v : ℝ) (F : Set (Set Plane)), (0 < l ∧ l < 1) → BddBelow (values l v F) := by
  intro l v F hl
  refine ⟨0, ?_⟩
  intro p hp
  rcases hp with ⟨E, hEF, hE, hArea, rfl⟩
  change 0 ≤ ∫ x, planeDensity l x ∂(H1.restrict (reducedBoundary E))
  apply MeasureTheory.integral_nonneg
  intro x
  exact le_trans (le_of_lt hl.1) (density_bounds l hl x).1

end BallDensity
end
