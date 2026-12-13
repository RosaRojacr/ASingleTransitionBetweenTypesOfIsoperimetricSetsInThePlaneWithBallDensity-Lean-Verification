import Paper.Small.small

namespace BallDensity.Paper


/-- A Type A disk's area fixes its radius, perimeter, and endpoint shape. -/
theorem diskAt : ArcGeometry → ∀ l v : ℝ, densityParam l → 0 < v →
    ∀ E : Set Plane, familyA E → weightedArea l E = v →
    v ≤ l * Real.pi ∧ E ∈ smallDisks l v ∧
      weightedPerimeter l E = 2 * Real.sqrt (Real.pi * l * v) ∧
      (v = l * Real.pi → E = unitDisk) := by
  intro g l v hl _ E hE hvol
  obtain ⟨c, r, hr, rfl, hsub⟩ := hE
  obtain ⟨hr1, _, harea, hperim⟩ := g.disk l c r hl hr hsub
  have hcoeff := mul_pos hl.1 Real.pi_pos
  have hscale := harea.symm.trans hvol
  have hradius : Real.sqrt (v / (l * Real.pi)) = r := by
    rw [← hscale, mul_div_cancel_left₀ _ hcoeff.ne', Real.sqrt_sq hr.le]
  have hr2 : r ^ 2 ≤ 1 := by
    simpa only [pow_two, mul_one] using mul_le_mul hr1 hr1 hr.le zero_le_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hscale]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr2 hcoeff.le
  · exact ⟨c, hradius.symm ▸ hsub, by rw [hradius]; exact Filter.Eventually.of_forall fun _ => Iff.rfl⟩
  · rw [hperim, diskPerimeterFormula l r hl.1 hr.le, hscale]
  · intro hv
    rw [hv, div_self hcoeff.ne', Real.sqrt_one] at hradius
    rw [← hradius] at hsub ⊢
    exact (ContractCheck.C227 c hsub).2

#print axioms diskRealization
#print axioms small
#print axioms diskAt

end BallDensity.Paper
