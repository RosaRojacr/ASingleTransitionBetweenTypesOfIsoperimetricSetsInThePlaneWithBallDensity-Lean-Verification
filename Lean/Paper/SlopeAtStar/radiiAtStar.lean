import Paper.Scope.explicitPersistence
import Paper.Slopes.slopes

noncomputable section
namespace BallDensity.Paper

theorem radiiAtStar (l : ℝ) (hl : densityParam l) :
    RB l (transitionArea l) = rB l (pZero l) ∧
    RC l (transitionArea l) = rC l (pZero l) := by
  obtain ⟨_, hcArea, hb, hbc⟩ := scalar_crossing l hl
  have hcancel := (ContractCheck.C157 l hl).2.2.1
  exact ⟨(hcancel _ hb.le).1, hcArea ▸ (hcancel _ (hb.trans hbc).le).2⟩

end BallDensity.Paper
end
