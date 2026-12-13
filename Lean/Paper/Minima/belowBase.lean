import Paper.Minima.lowMinDisk

namespace BallDensity.Paper
open Set


/-- Below the base volume, exactly the prescribed contained disks minimize, up to AE. -/
theorem belowBase : ArcGeometry → ContractCheck.targetC233 := by
  intro g l v hl hexists hexhaust hv hlt E
  constructor
  · intro hmin
    obtain ⟨F, hEF, hA, hAreaF⟩ := lowMinDisk g l v hl hexhaust hv hlt.le E hmin
    obtain ⟨c, hsub, hFc⟩ := (diskAt g l v hl hv F hA hAreaF).2.1
    refine ⟨c, hsub, ?_⟩
    filter_upwards [hEF, hFc] with x hx hy
    exact hx.trans hy
  · rintro ⟨c, hsub, hEc⟩
    let D := Metric.ball c (Real.sqrt (v / (l * Real.pi)))
    obtain ⟨_, hAdmD, hAreaD, hPerimD⟩ := diskRealization g l v hl hv c hsub
    obtain ⟨hAdmED, hAreaED, hPerimED⟩ := ContractCheck.C050 l E D hEc
    obtain ⟨M, hmin⟩ := hexists v hv
    obtain ⟨F, hMF, hA, hAreaF⟩ := lowMinDisk g l v hl hexhaust hv hlt.le M hmin
    have hPerimF := (diskAt g l v hl hv F hA hAreaF).2.2.1
    have hPerimMF := (ContractCheck.C050 l M F hMF).2.2
    exact ⟨hAdmED.mpr hAdmD, hAreaED.trans hAreaD,
      hPerimED.trans (hPerimD.trans (hPerimF.symm.trans (hPerimMF.symm.trans hmin.2.2)))⟩

end BallDensity.Paper
