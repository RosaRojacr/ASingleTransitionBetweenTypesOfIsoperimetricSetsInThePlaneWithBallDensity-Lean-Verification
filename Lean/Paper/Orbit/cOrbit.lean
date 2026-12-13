import Paper.Orbit.bOrbit

namespace BallDensity.Paper
open Set


/-- At a positive type-C volume, the inverse radius determines the whole AE rotation orbit. -/
theorem cOrbit : ArcGeometry → ContractCheck.targetC240 := by
  intro hG l v hl hv
  obtain ⟨_, invC, cancel, _, _, posC⟩ := ContractCheck.C157 l hl
  have hR := posC v hv
  have hArea := (invC v hv.le).2
  have radius_eq (S : ℝ) (hS : 0 < S) (h : areaC l S = v) : S = RC l v := by
    rw [← h, (cancel S hS.le).2]
  refine ⟨RC l v, ⟨hR, (repCValues hG l _ hl hR).2.1.trans hArea, ?_⟩, ?_⟩
  · apply Set.ext
    intro E
    constructor
    · rintro ⟨Y, hY, hVol, hAE⟩
      obtain ⟨S, hS, t, rfl⟩ := hY
      have hValue := (familyValuesC hG l S t hl hS).2.1
      have hRadius := radius_eq S hS (hValue.symm.trans hVol)
      exact ⟨t, hRadius ▸ hAE⟩
    · rintro ⟨t, hAE⟩
      exact ⟨rot t '' repC (RC l v), ⟨RC l v, hR, t, rfl⟩,
        (familyValuesC hG l _ t hl hR).2.1.trans hArea, hAE⟩
  · intro S hS
    exact radius_eq S hS.1 ((repCValues hG l S hl hS.1).2.1.symm.trans hS.2.1)

end BallDensity.Paper
