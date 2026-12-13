import Paper.Weights.repBValues

noncomputable section
namespace BallDensity.Paper
open Real Set MeasureTheory
open scoped ENNReal


theorem repCValues : ArcGeometry → ∀ l R : ℝ, densityParam l → 0 < R →
    admissible (repC R) ∧ weightedArea l (repC R) = areaC l R ∧
      weightedPerimeter l (repC R) = perimC l R := by
  intro hG l R hl hR
  obtain ⟨hAdm, hArc⟩ := hG.cArcs l R hl hR
  have hAngleRange := (angleC_inverse.2.2.1 R hR).1
  have hAngle : 0 < angleC R := hAngleRange.1
  have hAngleUpper : angleC R < Real.pi / 2 := hAngleRange.2
  have hInner : 0 ≤ 2 * R * angleC R := by positivity
  have hOuter : 0 ≤ 2 * R * (Real.pi - angleC R) := by
    have hpi : 0 ≤ Real.pi - angleC R := by linarith [hAngleUpper, Real.pi_pos]
    positivity
  refine ⟨hAdm, BallDensity.Finish.C130 l R hl hR, ?_⟩
  rw [hArc, (BallDensity.Finish.C117 R hR).1,
    (BallDensity.Finish.C117 R hR).2]
  rw [ENNReal.toReal_ofReal hInner, ENNReal.toReal_ofReal hOuter]
  dsimp [perimC]
  ring

#print axioms repBValues
#print axioms repCValues

end BallDensity.Paper

end
