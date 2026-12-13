import Paper.Scope.explicitPersistence
import Paper.Minima.largeMin
import Paper.Transfer.corollaryOne

namespace BallDensity.Paper

theorem atVolumeValues (l v p : ℝ) (F : Set (Set Plane))
    (hadm : ∀ X ∈ F, admissible X) (hsingle : values l v F = {p})
    {E : Set Plane} (hE : E ∈ atVolumeAE l v F) :
    admissible E ∧ weightedArea l E = v ∧ weightedPerimeter l E = p := by
  obtain ⟨X, hX, hAreaX, hEX⟩ := hE
  have hmem : weightedPerimeter l X ∈ values l v F := ⟨X, hX, hadm X hX, hAreaX, rfl⟩
  rw [hsingle, Set.mem_singleton_iff] at hmem
  obtain ⟨hAdm, hArea, hPerim⟩ := ContractCheck.C050 l E X hEX
  exact ⟨hAdm.mpr (hadm X hX), hArea.trans hAreaX, hPerim.trans hmem⟩

end BallDensity.Paper
