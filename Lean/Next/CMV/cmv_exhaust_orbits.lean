import Mathlib
import BallDensity.ContractCheck
import Next.Shapes.representativeB_iff

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- Translate the explicit CMV shape exhaustion input into the three
rotation-family alternatives, retaining the original competitor up to AE. -/
theorem cmv_exhaust_orbits (l v : ℝ) (E : Set Plane)
    (hl : 0 < l ∧ l < 1) (hExhaust : cmv_exhaustion l)
    (hv : 0 < v) (hmin : minimizer l v E) :
    ∃ F : Set Plane, AEset E F ∧
      (familyA F ∨ F ∈ familyB l ∨ F ∈ familyC) := by
  obtain ⟨F, hAE, hshape⟩ := hExhaust v E hv hmin
  refine ⟨F, hAE, ?_⟩
  rcases hshape with hA | hB | hC
  · exact Or.inl hA
  · exact Or.inr (Or.inl ((representativeB_iff l F hl).2 (Or.inr hB)))
  · exact Or.inr (Or.inr ((representativeC_iff F).2 hC))

#print axioms cmv_exhaust_orbits

end BallDensity
end
