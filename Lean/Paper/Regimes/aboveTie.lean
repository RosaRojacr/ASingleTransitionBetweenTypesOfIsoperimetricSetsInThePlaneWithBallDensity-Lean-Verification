import Paper.Regimes.atTie

namespace BallDensity.Paper


/-- Above the tie, exactly the Type C representatives minimize modulo null sets. -/
theorem aboveTie : ArcGeometry → ContractCheck.targetC238 := by
  intro g l v hl hexists hexhaust hlt E
  have horder := ((theoremOne g).1 l hl).2.1
  have hltProfiles := horder.2.2.2 v hlt
  have hne := ne_of_gt hltProfiles
  simpa only [min_eq_right hltProfiles.le, hne, and_false, false_or, and_true] using
    largeMinCases g l v hl hexists hexhaust (horder.1.trans hlt) E

#print axioms belowTie
#print axioms atTie
#print axioms aboveTie

end BallDensity.Paper
