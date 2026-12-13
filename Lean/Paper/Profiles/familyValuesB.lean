import Paper.Scope.explicitPersistence
import Paper.Weights.repCValues
import Paper.Rotations.orbitCompare

namespace BallDensity.Paper

open Set

theorem familyValuesB : ArcGeometry → ∀ l R t : ℝ, densityParam l → 0 ≤ R →
    let X := rot t '' repB l R
    admissible X ∧ weightedArea l X = areaB l R ∧
      weightedPerimeter l X = perimB l R := by
  intro hG l R t hl hR
  have hmem : repB l R ∈ familyB l := ⟨R, hR, 0, (rotZero _).symm⟩
  obtain ⟨hAdm, hArea, hPerim⟩ := repBValues hG l R hl hR
  obtain ⟨hRotAdm, hRotArea, hRotPerim⟩ := hG.rotate l t (repB l R) hl (Or.inl hmem) hAdm
  exact ⟨hRotAdm, hRotArea.trans hArea, hRotPerim.trans hPerim⟩

end BallDensity.Paper
