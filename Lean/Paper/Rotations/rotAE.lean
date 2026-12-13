import Paper.Rotations.rotCompose

namespace BallDensity.Paper
open Set MeasureTheory
open scoped symmDiff


/-- A rotation sends the null symmetric difference of AE-equal sets to a null set. -/
theorem rotAE : ∀ t : ℝ, ∀ X Y : Set Plane,
    AEset X Y → AEset (rot t '' X) (rot t '' Y) := by
  intro t X Y h
  rw [AEset, ← Filter.eventuallyEqSet_iff, ← MeasureTheory.measure_symmDiff_eq_zero_iff] at h ⊢
  have hrot := ContractCheck.C051 t (X ∆ Y)
  rw [← Set.image_symmDiff (Isometry.injective hrot.1) X Y, hrot.2.2.1, h]

end BallDensity.Paper
