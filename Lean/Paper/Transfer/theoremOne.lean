import Paper.Scope.explicitPersistence
import Paper.Profiles.realizes
import Paper.Analytic.Check01

namespace BallDensity.Paper

open Set Filter
open scoped Topology

theorem theoremOne : ArcGeometry → ContractCheck.targetC220 := by
  intro hG
  obtain ⟨hScalar, hAreaSmooth, hStarSmooth⟩ := explicitTransition
  refine ⟨?_, hAreaSmooth, ?_⟩
  · intro l hl
    have hReal : Realizes l := realizes hG l hl
    have hOrder := crossing_of_realization l hl hReal
    have hStar := hOrder.1
    have hPositive : 0 < l * Real.pi := mul_pos hl.1 Real.pi_pos
    have hNear : (fun v => profileB l v - profileC l v) =ᶠ[𝓝 (transitionArea l)]
        (fun v => B l v - C l v) := by
      filter_upwards [Ioi_mem_nhds hStar] with v hv
      have hv' : l * Real.pi < v := hv
      exact congrArg₂ (· - ·) (hReal.1 v hv'.le) (hReal.2 v (hPositive.trans hv'))
    obtain ⟨_, _, _, _, _, hDeriv, hDerivPos⟩ := hScalar l hl
    have hActualDeriv := HasDerivAt.congr_of_eventuallyEq hDeriv hNear
    refine ⟨?_, hOrder, ?_, rfl⟩
    · refine ⟨transitionArea l, ⟨hStar, (hOrder.2.1 _ hStar).mpr rfl⟩, ?_⟩
      rintro v ⟨hv, hEq⟩
      exact (hOrder.2.1 v hv).mp hEq
    · rw [hActualDeriv.deriv, ← hDeriv.deriv]
      exact hDerivPos
  · apply ContDiffOn.congr hStarSmooth
    intro l hl
    have hStar := (hScalar l hl).1
    exact (realizes hG l hl).1 _ hStar.le

end BallDensity.Paper
