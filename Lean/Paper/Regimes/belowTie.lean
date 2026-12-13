import Paper.Regimes.largeMinCases

namespace BallDensity.Paper


/-- Between the base and the tie, exactly the Type B representatives minimize modulo null sets. -/
theorem belowTie : ArcGeometry → ContractCheck.targetC236 := by
  intro g l v hl hexists hexhaust hv hlt E
  have horder := ((theoremOne g).1 l hl).2.1
  have hltProfiles := horder.2.2.1 v ⟨hv, hlt⟩
  have hne := ne_of_gt hltProfiles
  simpa only [min_eq_left hltProfiles.le, hne, and_true, and_false, or_false] using
    largeMinCases g l v hl hexists hexhaust hv E

end BallDensity.Paper
