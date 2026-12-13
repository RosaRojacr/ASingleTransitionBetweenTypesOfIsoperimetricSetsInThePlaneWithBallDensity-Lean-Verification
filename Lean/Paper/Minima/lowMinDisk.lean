import Paper.Scope.explicitPersistence
import Paper.Profiles.realizes
import Paper.Small.diskAt

namespace BallDensity.Paper

open Set

theorem lowMinDisk (g : ArcGeometry) (l v : ℝ) (hl : densityParam l)
    (hexhaust : cmv_exhaustion l) (hv : 0 < v) (hmax : v ≤ l * Real.pi)
    (E : Set Plane) (hmin : minimizer l v E) :
    ∃ F : Set Plane, AEset E F ∧ familyA F ∧ weightedArea l F = v := by
  obtain ⟨_, harea, hcompare⟩ := (ContractCheck.C061 l v E hl).mp hmin
  obtain ⟨F, hEF, hshape⟩ := cmv_exhaust_orbits l v E hl hexhaust hv hmin
  obtain ⟨hAdm, hAreaEF, hPerimEF⟩ := ContractCheck.C050 l E F hEF
  have hAreaF := hAreaEF.symm.trans harea
  rcases hshape with hA | hB | hC
  · exact ⟨F, hEF, hA, hAreaF⟩
  · obtain ⟨R, hR, t, rfl⟩ := hB
    have hRadiusArea := (familyValuesB g l R t hl hR).2.1.symm.trans hAreaF
    have hR0 : R = 0 := by
      apply le_antisymm _ hR
      apply le_of_not_gt
      intro hpos
      have hlt := (ContractCheck.C147 l hl).2.1 (mem_Ici.mpr (le_refl 0))
        (mem_Ici.mpr hR) hpos
      rw [(ContractCheck.C139 l hl).1, hRadiusArea] at hlt
      exact (not_lt_of_ge hmax) hlt
    subst R
    have hzero : rot t (0 : Plane) = 0 := by
      ext i
      fin_cases i <;> simp [rot]
    have hunit : rot t '' repB l 0 = unitDisk := by
      rw [ContractCheck.C054, unitDisk, rot_image_ball, hzero]
    rw [hunit] at hEF hAreaF
    exact ⟨unitDisk, hEF, ⟨0, 1, one_pos, rfl, fun _ hx => hx⟩, hAreaF⟩
  · obtain ⟨D, _, hAdmD, hAreaD, hPerimD⟩ := small g l v hl hv hmax
    have hval : weightedPerimeter l F ∈ values l v familyC :=
      ⟨F, hC, hAdm.mp hmin.1, hAreaF, rfl⟩
    rw [(singletonValues g l hl).2 v hv, Set.mem_singleton_iff,
      ← (realizes g l hl).2 v hv] at hval
    have hle := hcompare D hAdmD hAreaD
    rw [hPerimEF, hval, hPerimD] at hle
    exact ((not_lt_of_ge hle) (lemma_four_of_realization l v hl hv (realizes g l hl))).elim

end BallDensity.Paper
