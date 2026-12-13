import Paper.Scope.explicitPersistence

noncomputable section
namespace BallDensity.Paper

open Real Set MeasureTheory
open scoped ENNReal

theorem repBValues : ArcGeometry → ∀ l R : ℝ, densityParam l → 0 ≤ R →
    admissible (repB l R) ∧ weightedArea l (repB l R) = areaB l R ∧
      weightedPerimeter l (repB l R) = perimB l R := by
  intro hG l R hl hR
  by_cases hzero : R = 0
  · subst R
    have hdisk := hG.disk l 0 1 ⟨hl.1, hl.2⟩ (by norm_num) (by
      intro x hx
      exact hx)
    rw [EB_endpoint l]
    have hAdm := hdisk.2.1
    obtain ⟨hArea0, hPerim0, _, _, _⟩ := endpoint_values l hl
    refine ⟨hAdm, ?_, ?_⟩
    · calc
        weightedArea l unitDisk = l * Real.pi := by
          simpa [unitDisk] using hdisk.2.2.1
        _ = areaB l 0 := hArea0.symm
    · calc
        weightedPerimeter l unitDisk = 2 * l * Real.pi := by
          simpa [unitDisk] using hdisk.2.2.2
        _ = perimB l 0 := hPerim0.symm
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
    obtain ⟨hAdm, hArc⟩ := hG.bArcs l R hl hRpos
    have hBeta := ((beta_inverse l hl).2.1 R hR).2.1
    have hAngle := (angle_constants l hl).1
    have hAlpha : 0 ≤ alpha l R := by
      unfold alpha
      linarith [hBeta.1, hAngle]
    have hOuter : 0 ≤ Real.pi - beta l R := by
      linarith [hBeta.2, hAngle]
    refine ⟨hAdm, BallDensity.Finish.C128 l R hl hRpos, ?_⟩
    rw [hArc, (BallDensity.Finish.C116 l R hl hRpos).1,
      (BallDensity.Finish.C116 l R hl hRpos).2]
    rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hAlpha),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) hRpos.le) hOuter)]
    dsimp [perimB]
    ring

end BallDensity.Paper
end
