import Paper.SlopeAtStar.transverse

noncomputable section
namespace BallDensity.Paper


/-- The explicit perimeter at the crossing is the zero of the common-area difference. -/
theorem priceAtStar : ∀ l : ℝ, densityParam l → starP l = pZero l := by
  intro l hl
  have hp := (ContractCheck.C203 l hl).2.1
  change perimB l (RB l (transitionArea l)) = pZero l
  rw [(radiiAtStar l hl).1]
  exact ((ContractCheck.C181 l hl).1 _ hp.le).1

#print axioms transverse
#print axioms priceAtStar
end BallDensity.Paper

end
