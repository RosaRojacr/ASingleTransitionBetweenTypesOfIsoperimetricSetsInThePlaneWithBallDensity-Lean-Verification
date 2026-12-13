import BallDensity.Inverse.beta_anti

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


-- C106
theorem beta_inverse : ∀ l : ℝ, densityParam l → beta l 0 = Real.pi - angleA l ∧
    (∀ R : ℝ, 0 ≤ R → beta l R = Real.pi / 2 - Real.arctan ((R - l) / sineA l) ∧
      beta l R ∈ Set.Ioc 0 (Real.pi - angleA l) ∧ beta l R < Real.pi ∧
      Real.cos (beta l R) / Real.sin (beta l R) = (R - l) / sineA l ∧ radiusOfBeta l (beta l R) = R) ∧
    (∀ t ∈ Set.Ioc 0 (Real.pi - angleA l), beta l (radiusOfBeta l t) = t) := by
  intro l hl
  obtain ⟨ha, hu, _, _, hs, _⟩ := angle_constants l hl
  have left : ∀ t ∈ Ioc 0 (Real.pi - angleA l), beta l (radiusOfBeta l t) = t := by
    intro t ht
    have ht' := ht.2
    change angleC ((l + sineA l * (Real.cos t / Real.sin t) - l) / sineA l) = t
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne']
    exact inv_cot _ ht.1 (by linarith)
  have he := left _ (show Real.pi - angleA l ∈ Ioc 0 (Real.pi - angleA l) from
    ⟨by linarith [Real.pi_pos], le_rfl⟩)
  rw [radiusOfBeta_endpoint_zero l hl] at he
  refine ⟨he, ?_, left⟩
  intro R hR
  have hm := (beta_anti l hl).antitone hR
  rw [he] at hm
  have hc : Real.cos (beta l R) / Real.sin (beta l R) = (R - l) / sineA l := cot_inv _
  refine ⟨rfl, ⟨sub_pos.mpr (Real.arctan_lt_pi_div_two _), hm⟩, by linarith, hc, ?_⟩
  rw [radiusOfBeta, hc, mul_div_cancel₀ _ hs.ne']; ring

end BallDensity
end
