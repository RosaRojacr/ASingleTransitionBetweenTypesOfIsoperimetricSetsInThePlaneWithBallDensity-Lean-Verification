import Paper.Scope.explicitPersistence
import Paper.Regimes.aboveTie
import Paper.Orbit.oneOrbit
import Paper.Distinct.distinct

namespace BallDensity.Paper
open Set

theorem mem_own_orbit (X : Set Plane) : X ∈ orbitAE X := by
  refine ⟨0, ?_⟩
  rw [rotZero]
  exact Filter.Eventually.of_forall fun _ => Iff.rfl

end BallDensity.Paper
