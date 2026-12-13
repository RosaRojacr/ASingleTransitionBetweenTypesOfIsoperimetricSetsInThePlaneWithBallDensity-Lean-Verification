import Paper.Profiles.familyValuesC

namespace BallDensity.Paper
open Set


theorem singletonValues : ArcGeometry → ContractCheck.targetC158 := by
  intro hG l hl
  obtain ⟨invB, invC, cancel, _, _, posC⟩ := ContractCheck.C157 l hl
  constructor
  · intro v hv
    ext p
    constructor
    · rintro ⟨E, hE, _, hvE, hpE⟩
      obtain ⟨R, hR, t, rfl⟩ := hE
      obtain ⟨_, hArea, hPerim⟩ := familyValuesB hG l R t hl hR
      have hRadius : RB l v = R := (hArea.symm.trans hvE) ▸ (cancel R hR).1
      rw [Set.mem_singleton_iff, hRadius, ← hPerim, hpE]
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      obtain ⟨hR, hAreaInv⟩ := invB v hv
      obtain ⟨hAdm, hArea, hPerim⟩ := repBValues hG l (RB l v) hl hR
      exact ⟨repB l (RB l v), ⟨RB l v, hR, 0, (rotZero _).symm⟩,
        hAdm, hArea.trans hAreaInv, hPerim⟩
  · intro v hv
    ext p
    constructor
    · rintro ⟨E, hE, _, hvE, hpE⟩
      obtain ⟨R, hR, t, rfl⟩ := hE
      obtain ⟨_, hArea, hPerim⟩ := familyValuesC hG l R t hl hR
      have hRadius : RC l v = R := (hArea.symm.trans hvE) ▸ (cancel R hR.le).2
      rw [Set.mem_singleton_iff, hRadius, ← hPerim, hpE]
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      have hR := posC v hv
      obtain ⟨hAdm, hArea, hPerim⟩ := repCValues hG l (RC l v) hl hR
      exact ⟨repC (RC l v), ⟨RC l v, hR, 0, (rotZero _).symm⟩,
        hAdm, hArea.trans (invC v hv.le).2, hPerim⟩

end BallDensity.Paper
