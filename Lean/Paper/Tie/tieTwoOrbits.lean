import Paper.Tie.mem_own_orbit

namespace BallDensity.Paper
open Set


/-- At the transition the two unrotated representatives minimize, and their AE orbits
partition the entire minimizing class. -/
theorem tieTwoOrbits : ArcGeometry → ContractCheck.targetC243 := by
  intro g l hl hexists hexhaust
  let v := transitionArea l
  have hv : l * Real.pi < v := (scalar_crossing l hl).1
  have hvpos : 0 < v := (mul_pos hl.1 Real.pi_pos).trans hv
  obtain ⟨R, ⟨hR, hAreaR, hOrbitB⟩, _⟩ := bOrbit g l v hl hv.le
  obtain ⟨S, ⟨hS, _, hOrbitC⟩, _⟩ := cOrbit g l v hl hvpos
  obtain ⟨_, _, cancel, _, posB, _⟩ := ContractCheck.C157 l hl
  have hRB : RB l v = R := by
    rw [← hAreaR, (repBValues g l R hl hR).2.1, (cancel R hR).1]
  have hRpos : 0 < R := hRB ▸ posB v hv
  have hTie := atTie g l v hl hexists hexhaust (rfl : v = transitionArea l)
  refine ⟨R, S, hRpos, hS, ?_, ?_, ?_, distinct l R S hl hR hS⟩
  · apply (hTie (repB l R)).mpr
    apply Or.inl
    rw [hOrbitB]
    exact mem_own_orbit (repB l R)
  · apply (hTie (repC S)).mpr
    apply Or.inr
    rw [hOrbitC]
    exact mem_own_orbit (repC S)
  · apply Set.ext
    intro E
    rw [Set.mem_union, ← hOrbitB, ← hOrbitC]
    exact hTie E

#print axioms tieTwoOrbits
end BallDensity.Paper
