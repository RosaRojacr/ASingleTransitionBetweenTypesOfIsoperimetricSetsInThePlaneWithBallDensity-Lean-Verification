import Paper.Rotations.rotAE

namespace BallDensity.Paper
open Set MeasureTheory
open scoped symmDiff


/-- Two sets in the same AE rotation orbit differ by one rotation modulo null sets. -/
theorem orbitCompare : ∀ X E F : Set Plane, E ∈ orbitAE X → F ∈ orbitAE X →
    ∃ t : ℝ, AEset E (rot t '' F) := by
  intro X E F hE hF
  obtain ⟨a, ha⟩ := hE
  obtain ⟨b, hb⟩ := hF
  refine ⟨a - b, ?_⟩
  have h := rotAE (a - b) F (rot b '' X) hb
  rw [rotCompose, sub_add_cancel] at h
  filter_upwards [ha, h] with x hx hy
  exact hx.trans hy.symm

#print axioms rotZero
#print axioms rotCompose
#print axioms rotAE
#print axioms orbitCompare
end BallDensity.Paper
