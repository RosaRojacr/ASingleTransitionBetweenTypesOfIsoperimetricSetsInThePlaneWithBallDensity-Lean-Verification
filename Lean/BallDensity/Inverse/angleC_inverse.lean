import BallDensity.Inverse.beta_radius_antiEquiv

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


-- C107
theorem angleC_inverse : StrictAntiOn radiusOfCangle (Set.Ioo 0 (Real.pi / 2)) ∧
    Set.BijOn radiusOfCangle (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 0) ∧
    (∀ R : ℝ, 0 < R → angleC R ∈ Set.Ioo 0 (Real.pi / 2) ∧ angleC R = Real.arctan (1 / R) ∧
      angleC R = Real.pi / 2 - Real.arctan R ∧ radiusOfCangle (angleC R) = R) ∧
    (∀ t ∈ Set.Ioo 0 (Real.pi / 2), angleC (radiusOfCangle t) = t) := by
  have left : ∀ t ∈ Ioo 0 (Real.pi / 2), angleC (radiusOfCangle t) = t := by
    intro t ht
    exact inv_cot t ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
  have pos (R : ℝ) (hR : 0 < R) : angleC R ∈ Ioo 0 (Real.pi / 2) :=
    ⟨sub_pos.mpr (Real.arctan_lt_pi_div_two _), sub_lt_self _ (Real.arctan_pos.mpr hR)⟩
  have dec : StrictAntiOn radiusOfCangle (Ioo 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    rw [← angle_anti.lt_iff_gt, left x hx, left y hy]
    exact hxy
  refine ⟨dec, ⟨?_, dec.injOn, ?_⟩, ?_, left⟩
  · intro t ht
    change 0 < radiusOfCangle t
    rw [← angle_anti.lt_iff_gt, left t ht, show angleC 0 = Real.pi / 2 by simp [angleC]]
    exact ht.2
  · intro R hR
    exact ⟨angleC R, pos R hR, cot_inv R⟩
  · intro R hR
    exact ⟨pos R hR, by rw [one_div, Real.arctan_inv_of_pos hR, angleC], rfl, cot_inv R⟩
end BallDensity

end
