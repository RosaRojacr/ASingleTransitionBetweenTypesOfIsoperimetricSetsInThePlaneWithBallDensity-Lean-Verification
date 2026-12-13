import Paper.Analytic.starPSmooth

noncomputable section
namespace BallDensity.Paper
open Set
open scoped ContDiff


/-- Theorem 1 for the two explicit scalar profiles, without a realization premise. -/
theorem explicitTransition : ExplicitTransition := by
  refine ⟨?_, areaSmooth, starPSmooth⟩
  intro l hl
  have hv := (scalar_crossing l hl).1
  have heq : B l (transitionArea l) = C l (transitionArea l) :=
    (scalar_order l _ hl hv).2.1.mpr rfl
  refine ⟨hv, ⟨transitionArea l, ⟨hv, heq⟩, ?_⟩, heq, ?_, ?_, transverse l hl⟩
  · rintro v ⟨hv', heq'⟩
    exact (scalar_order l v hl hv').2.1.mp heq'
  · intro v hv'
    exact (scalar_order l v hl hv'.1).1.mpr hv'.2
  · intro v hv'
    exact (scalar_order l v hl (hv.trans hv')).2.2.mpr hv'

end BallDensity.Paper
end
