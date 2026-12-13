import Paper.Minima.belowBase

namespace BallDensity.Paper
open Set


/-- At the base volume, every minimizer agrees almost everywhere with the unit disk. -/
theorem base : ArcGeometry → ContractCheck.targetC234 := by
  intro g l hl hexists hexhaust E
  have hv := mul_pos hl.1 Real.pi_pos
  have necessary (M : Set Plane) (hmin : minimizer l (l * Real.pi) M) : AEset M unitDisk := by
    obtain ⟨F, hMF, hA, hAreaF⟩ := lowMinDisk g l (l * Real.pi) hl hexhaust hv le_rfl M hmin
    have hunit := (diskAt g l (l * Real.pi) hl hv F hA hAreaF).2.2.2 rfl
    rwa [hunit] at hMF
  refine ⟨necessary E, ?_⟩
  intro hE
  obtain ⟨M, hmin⟩ := hexists (l * Real.pi) hv
  have hEM : AEset E M := by
    filter_upwards [hE, necessary M hmin] with x hx hy
    exact hx.trans hy.symm
  obtain ⟨hAdm, hArea, hPerim⟩ := ContractCheck.C050 l E M hEM
  exact ⟨hAdm.mpr hmin.1, hArea.trans hmin.2.1, hPerim.trans hmin.2.2⟩

end BallDensity.Paper
