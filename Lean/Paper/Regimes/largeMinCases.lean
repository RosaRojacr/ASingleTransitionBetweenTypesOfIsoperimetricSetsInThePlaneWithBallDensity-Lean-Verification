import Paper.Regimes.atVolumeValues

namespace BallDensity.Paper


theorem largeMinCases (g : ArcGeometry) (l v : ℝ) (hl : densityParam l)
    (hexists : cmv_existence l) (hexhaust : cmv_exhaustion l) (hv : l * Real.pi < v)
    (E : Set Plane) :
    minimizer l v E ↔
      (E ∈ atVolumeAE l v (familyB l) ∧ profileB l v = min (profileB l v) (profileC l v)) ∨
      (E ∈ atVolumeAE l v familyC ∧ profileC l v = min (profileB l v) (profileC l v)) := by
  rw [← largeMin g l v hl hexists hexhaust hv]
  have hpos := (mul_pos hl.1 Real.pi_pos).trans hv
  obtain ⟨hB, hC⟩ := singletonValues g l hl
  obtain ⟨hpB, hpC⟩ := realizes g l hl
  have bData (hE : E ∈ atVolumeAE l v (familyB l)) :
      admissible E ∧ weightedArea l E = v ∧ weightedPerimeter l E = profileB l v := by
    apply atVolumeValues l v _ (familyB l) _ _ hE
    · rintro X ⟨R, hR, t, rfl⟩
      exact (familyValuesB g l R t hl hR).1
    · rw [hpB v hv.le]
      exact hB v hv.le
  have cData (hE : E ∈ atVolumeAE l v familyC) :
      admissible E ∧ weightedArea l E = v ∧ weightedPerimeter l E = profileC l v := by
    apply atVolumeValues l v _ familyC _ _ hE
    · rintro X ⟨R, hR, t, rfl⟩
      exact (familyValuesC g l R t hl hR).1
    · rw [hpC v hpos]
      exact hC v hpos
  constructor
  · intro hmin
    obtain ⟨X, hEX, hshape⟩ := BallDensity.C225 l v E hl hexhaust hpos hmin
    have hAreaX := (ContractCheck.C050 l E X hEX).2.1.symm.trans hmin.2.1
    rcases hshape with hA | hB | hC
    · exact ((not_lt_of_ge (diskAt g l v hl hpos X hA hAreaX).1) hv).elim
    · have hmem : E ∈ atVolumeAE l v (familyB l) := ⟨X, hB, hAreaX, hEX⟩
      exact Or.inl ⟨hmem, (bData hmem).2.2.symm.trans hmin.2.2⟩
    · have hmem : E ∈ atVolumeAE l v familyC := ⟨X, hC, hAreaX, hEX⟩
      exact Or.inr ⟨hmem, (cData hmem).2.2.symm.trans hmin.2.2⟩
  · rintro (⟨hE, hp⟩ | ⟨hE, hp⟩)
    · obtain ⟨ha, hvE, hpE⟩ := bData hE
      exact ⟨ha, hvE, hpE.trans hp⟩
    · obtain ⟨ha, hvE, hpE⟩ := cData hE
      exact ⟨ha, hvE, hpE.trans hp⟩

end BallDensity.Paper
