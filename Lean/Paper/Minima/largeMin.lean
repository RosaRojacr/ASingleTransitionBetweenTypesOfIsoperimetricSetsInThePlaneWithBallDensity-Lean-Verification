import Paper.Minima.base

namespace BallDensity.Paper
open Set


/-- Above the base volume the unrestricted profile is the lesser of the two realized profiles. -/
theorem largeMin : ArcGeometry → ContractCheck.targetC235 := by
  intro g l v hl hexists hexhaust hlt
  have hv := (mul_pos hl.1 Real.pi_pos).trans hlt
  obtain ⟨M, hmin⟩ := hexists v hv
  obtain ⟨_, _, hcompare⟩ := (ContractCheck.C061 l v M hl).mp hmin
  obtain ⟨invB, invC, _, _, _, posC⟩ := ContractCheck.C157 l hl
  obtain ⟨hRB, hInvAreaB⟩ := invB v hlt.le
  obtain ⟨hAdmB, hAreaB, hPerimB⟩ := repBValues g l (RB l v) hl hRB
  obtain ⟨hAdmC, hAreaC, hPerimC⟩ := repCValues g l (RC l v) hl (posC v hv)
  obtain ⟨hProfileB, hProfileC⟩ := realizes g l hl
  have hupperB := hcompare (repB l (RB l v)) hAdmB (hAreaB.trans hInvAreaB)
  have hupperC := hcompare (repC (RC l v)) hAdmC (hAreaC.trans (invC v hv.le).2)
  rw [hmin.2.2, hPerimB, ← hProfileB v hlt.le] at hupperB
  rw [hmin.2.2, hPerimC, ← hProfileC v hv] at hupperC
  apply le_antisymm (le_min hupperB hupperC)
  obtain ⟨F, hMF, hshape⟩ := cmv_exhaust_orbits l v M hl hexhaust hv hmin
  obtain ⟨hAdm, hArea, hPerim⟩ := ContractCheck.C050 l M F hMF
  have hAreaF := hArea.symm.trans hmin.2.1
  have hAdmF := hAdm.mp hmin.1
  have hPerimF := hPerim.symm.trans hmin.2.2
  obtain ⟨hSingletonB, hSingletonC⟩ := singletonValues g l hl
  rcases hshape with hA | hB | hC
  · exact ((not_lt_of_ge (diskAt g l v hl hv F hA hAreaF).1) hlt).elim
  · have hval : isopProfile l v ∈ values l v (familyB l) := ⟨F, hB, hAdmF, hAreaF, hPerimF⟩
    rw [hSingletonB v hlt.le, Set.mem_singleton_iff, ← hProfileB v hlt.le] at hval
    rw [hval]
    exact min_le_left _ _
  · have hval : isopProfile l v ∈ values l v familyC := ⟨F, hC, hAdmF, hAreaF, hPerimF⟩
    rw [hSingletonC v hv, Set.mem_singleton_iff, ← hProfileC v hv] at hval
    rw [hval]
    exact min_le_right _ _

#print axioms belowBase
#print axioms base
#print axioms largeMin

end BallDensity.Paper
