import BallDensity.Geometry.EB_endpoint

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C021
 def repC (R : ℝ) : Set Plane := Metric.ball (centerC R) R

-- C022
 def rot (t : ℝ) (x : Plane) : Plane := (Real.cos t * x 0 - Real.sin t * x 1) • e1 + (Real.sin t * x 0 + Real.cos t * x 1) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Plane)

-- C023
 def familyB (l : ℝ) : Set (Set Plane) := {E | ∃ R : ℝ, 0 ≤ R ∧ ∃ t : ℝ, E = rot t '' repB l R}

-- C024
 def familyC : Set (Set Plane) := {E | ∃ R : ℝ, 0 < R ∧ ∃ t : ℝ, E = rot t '' repC R}

-- C025
 def familyA (E : Set Plane) : Prop := ∃ (c : Plane) (r : ℝ), 0 < r ∧ E = Metric.ball c r ∧ E ⊆ unitDisk

-- C026
 def AEset (E F : Set Plane) : Prop := ∀ᵐ x ∂(volume : Measure Plane), x ∈ E ↔ x ∈ F

-- C027
 def planeDensity (l : ℝ) (x : Plane) : ℝ := if ‖x‖ ≤ 1 then l else 1

-- C028
 theorem density_bounds : ∀ (l : ℝ), (0 < l ∧ l < 1) → ∀ x : Plane, l ≤ planeDensity l x ∧ planeDensity l x ≤ 1 := by
  intro l hl x
  by_cases hx : ‖x‖ ≤ 1
  · simp [planeDensity, hx, le_of_lt hl.2]
  · simp [planeDensity, hx, le_of_lt hl.2]

end BallDensity
end
