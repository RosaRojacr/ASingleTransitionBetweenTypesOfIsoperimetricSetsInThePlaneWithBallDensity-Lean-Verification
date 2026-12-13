import Paper.Regimes.belowTie

namespace BallDensity.Paper


/-- At the tie, representatives from either family minimize modulo null sets. -/
theorem atTie : ArcGeometry → ContractCheck.targetC237 := by
  intro g l v hl hexists hexhaust hTie E
  have horder := ((theoremOne g).1 l hl).2.1
  have hv : l * Real.pi < v := hTie.symm ▸ horder.1
  have heq := (horder.2.1 v hv).mpr hTie
  have h := largeMinCases g l v hl hexists hexhaust hv E
  rw [min_eq_left heq.le, ← heq] at h
  simpa only [and_true] using h

end BallDensity.Paper
