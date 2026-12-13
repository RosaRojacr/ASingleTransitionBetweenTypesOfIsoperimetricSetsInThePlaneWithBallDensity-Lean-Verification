import Paper.Scope.explicitPersistence
import Paper.Profiles.realizes

namespace BallDensity.Paper
open Set

/-- At a type-B volume, the inverse radius determines the whole AE rotation orbit. -/
theorem bOrbit : ArcGeometry → ContractCheck.targetC239 := by
  intro hG l v hl hv
  obtain ⟨invB, _, cancel, _, _, _⟩ := ContractCheck.C157 l hl
  obtain ⟨hR, hArea⟩ := invB v hv
  have radius_eq (S : ℝ) (hS : 0 ≤ S) (h : areaB l S = v) : S = RB l v := by
    rw [← h, (cancel S hS).1]
  refine ⟨RB l v, ⟨hR, (repBValues hG l _ hl hR).2.1.trans hArea, ?_⟩, ?_⟩
  · apply Set.ext
    intro E
    constructor
    · rintro ⟨Y, hY, hVol, hAE⟩
      obtain ⟨S, hS, t, rfl⟩ := hY
      have hValue := (familyValuesB hG l S t hl hS).2.1
      have hRadius := radius_eq S hS (hValue.symm.trans hVol)
      exact ⟨t, hRadius ▸ hAE⟩
    · rintro ⟨t, hAE⟩
      exact ⟨rot t '' repB l (RB l v), ⟨RB l v, hR, t, rfl⟩,
        (familyValuesB hG l _ t hl hR).2.1.trans hArea, hAE⟩
  · intro S hS
    exact radius_eq S hS.1 ((repBValues hG l S hl hS.1).2.1.symm.trans hS.2.1)

end BallDensity.Paper
