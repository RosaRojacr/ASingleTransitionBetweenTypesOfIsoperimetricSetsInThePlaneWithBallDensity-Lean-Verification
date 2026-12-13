import Paper.Orbit.cOrbit

namespace BallDensity.Paper
open Set


/-- Two AE representatives of candidates in the same family and volume differ by a rotation. -/
theorem oneOrbit : ArcGeometry → ContractCheck.targetC241 := by
  intro hG l v F hl hFamily E hE X hX
  rcases hFamily with rfl | rfl
  · have hv : l * Real.pi ≤ v := by
      obtain ⟨Y, hY, hVol, _⟩ := hE
      obtain ⟨R, hR, t, rfl⟩ := hY
      have hRange : areaB l R ∈ Ici (l * Real.pi) :=
        Set.BijOn.mapsTo (ContractCheck.C153 l hl).1.1 hR
      exact (show l * Real.pi ≤ areaB l R from hRange).trans_eq
        ((familyValuesB hG l R t hl hR).2.1.symm.trans hVol)
    obtain ⟨R, ⟨_, _, hOrbit⟩, _⟩ := bOrbit hG l v hl hv
    rw [hOrbit] at hE hX
    exact orbitCompare (repB l R) E X hE hX
  · have hv : 0 < v := by
      obtain ⟨Y, hY, hVol, _⟩ := hE
      obtain ⟨R, hR, t, rfl⟩ := hY
      have hRange : areaC l R ∈ Ioi (0 : ℝ) :=
        Set.BijOn.mapsTo (ContractCheck.C153 l hl).2.2.2 hR
      exact (show 0 < areaC l R from hRange).trans_eq
        ((familyValuesC hG l R t hl hR).2.1.symm.trans hVol)
    obtain ⟨R, ⟨_, _, hOrbit⟩, _⟩ := cOrbit hG l v hl hv
    rw [hOrbit] at hE hX
    exact orbitCompare (repC R) E X hE hX

#print axioms bOrbit
#print axioms cOrbit
#print axioms oneOrbit

end BallDensity.Paper
