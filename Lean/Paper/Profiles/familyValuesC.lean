import Paper.Profiles.familyValuesB

namespace BallDensity.Paper
open Set


theorem familyValuesC : ArcGeometry → ∀ l R t : ℝ, densityParam l → 0 < R →
    let X := rot t '' repC R
    admissible X ∧ weightedArea l X = areaC l R ∧
      weightedPerimeter l X = perimC l R := by
  intro hG l R t hl hR
  have hmem : repC R ∈ familyC := ⟨R, hR, 0, (rotZero _).symm⟩
  obtain ⟨hAdm, hArea, hPerim⟩ := repCValues hG l R hl hR
  obtain ⟨hRotAdm, hRotArea, hRotPerim⟩ := hG.rotate l t (repC R) hl (Or.inr hmem) hAdm
  exact ⟨hRotAdm, hRotArea.trans hArea, hRotPerim.trans hPerim⟩

end BallDensity.Paper
