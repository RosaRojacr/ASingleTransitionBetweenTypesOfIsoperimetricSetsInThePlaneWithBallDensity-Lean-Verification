import Paper.Scope.explicitPersistence
import Paper.Regimes.aboveTie
import Paper.Orbit.oneOrbit

namespace BallDensity.Paper

open Set

/-- The five volume regimes, uniqueness up to rotation in each large-volume family,
and the unique volume where both families attain the unrestricted minimum. -/
theorem corollaryTwo : ArcGeometry → ContractCheck.targetC250 := by
  intro g l hl hexists hexhaust
  refine ⟨?_, fun v F hF => oneOrbit g l v F hl hF, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      exact Set.ext fun E => belowBase g l v hl hexists hexhaust hv.1 hv.2 E
    · exact Set.ext fun E => base g l hl hexists hexhaust E
    · intro v hv
      exact Set.ext fun E => belowTie g l v hl hexists hexhaust hv.1 hv.2 E
    · refine Set.ext fun E => ?_
      rw [Set.mem_union]
      exact atTie g l (transitionArea l) hl hexists hexhaust rfl E
    · intro v hv
      exact Set.ext fun E => aboveTie g l v hl hexists hexhaust hv E
  · intro v hv
    have hpos := (mul_pos hl.1 Real.pi_pos).trans hv
    constructor
    · rintro ⟨⟨X, hX, hminX⟩, ⟨Y, hY, hminY⟩⟩
      have hvalB : isopProfile l v ∈ values l v (familyB l) :=
        ⟨X, hX, hminX.1, hminX.2.1, hminX.2.2⟩
      have hvalC : isopProfile l v ∈ values l v familyC :=
        ⟨Y, hY, hminY.1, hminY.2.1, hminY.2.2⟩
      obtain ⟨hsB, hsC⟩ := singletonValues g l hl
      obtain ⟨hpB, hpC⟩ := realizes g l hl
      rw [hsB v hv.le, Set.mem_singleton_iff, ← hpB v hv.le] at hvalB
      rw [hsC v hpos, Set.mem_singleton_iff, ← hpC v hpos] at hvalC
      exact (((theoremOne g).1 l hl).2.1.2.1 v hv).mp (hvalB.symm.trans hvalC)
    · intro htie
      obtain ⟨invB, invC, _, _, _, posC⟩ := ContractCheck.C157 l hl
      obtain ⟨hRB, hVolB⟩ := invB v hv.le
      have hRC := posC v hpos
      have hB : repB l (RB l v) ∈ familyB l := ⟨RB l v, hRB, 0, (rotZero _).symm⟩
      have hC : repC (RC l v) ∈ familyC := ⟨RC l v, hRC, 0, (rotZero _).symm⟩
      have hAreaB := (repBValues g l _ hl hRB).2.1.trans hVolB
      have hAreaC := (repCValues g l _ hl hRC).2.1.trans (invC v hpos.le).2
      refine ⟨⟨_, hB, (atTie g l v hl hexists hexhaust htie _).mpr (Or.inl ?_)⟩,
        ⟨_, hC, (atTie g l v hl hexists hexhaust htie _).mpr (Or.inr ?_)⟩⟩
      · exact ⟨_, hB, hAreaB, Filter.Eventually.of_forall fun _ => Iff.rfl⟩
      · exact ⟨_, hC, hAreaC, Filter.Eventually.of_forall fun _ => Iff.rfl⟩

#print axioms corollaryTwo

end BallDensity.Paper
