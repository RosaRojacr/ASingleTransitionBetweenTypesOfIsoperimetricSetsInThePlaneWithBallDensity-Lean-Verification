import BallDensity.Transport.sign_transport

noncomputable section
namespace BallDensity
open Set Real Filter


/-- The quantitative tail and IVT step in Section 5. Only a one-sided derivative bound
on the open ray is required. The left endpoint is handled by continuity. -/
theorem unique_zero_of_slope (G : ℝ → ℝ) (p₀ c : ℝ) (hc : 0 < c) (hg : 0 < G p₀)
    (hcont : ContinuousOn G (Ici p₀))
    (hd : ∀ p > p₀, ∃ d, HasDerivAt G d p ∧ d < -c) :
    (∀ p > p₀, G p < G p₀ - c * (p - p₀)) ∧ StrictAntiOn G (Ici p₀) ∧
    ∃! p, p₀ < p ∧ G p = 0 := by
  have secant (x y : ℝ) (hx : p₀ ≤ x) (hxy : x < y) : G y < G x - c * (y - x) := by
    have diff : DifferentiableOn ℝ G (Ioo x y) := by
      intro z hz
      obtain ⟨_, h, _⟩ := hd z (hx.trans_lt hz.1)
      exact h.differentiableAt.differentiableWithinAt
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope G hxy
      (hcont.mono (fun _ h => hx.trans h.1)) diff
    obtain ⟨d, h, hlt⟩ := hd z (hx.trans_lt hz.1)
    rw [h.deriv] at he
    have hmul := (div_lt_iff₀ (sub_pos.mpr hxy)).mp (he ▸ hlt : (G y - G x) / (y - x) < -c)
    linarith
  have anti : StrictAntiOn G (Ici p₀) := by
    intro x hx y _ hxy
    exact (secant x y hx hxy).trans (sub_lt_self _ (mul_pos hc (sub_pos.mpr hxy)))
  refine ⟨fun p => secant p₀ p le_rfl, anti, ?_⟩
  let b := p₀ + G p₀ / c
  have hb : p₀ < b := lt_add_of_pos_right _ (div_pos hg hc)
  have endneg : G b < 0 := by
    have e : c * (b - p₀) = G p₀ := by dsimp [b]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
    linarith [secant p₀ b le_rfl hb]
  obtain ⟨p, hp, hp0⟩ := intermediate_value_Icc' hb.le
    (hcont.mono (fun _ h => h.1)) (show (0 : ℝ) ∈ Icc (G b) (G p₀) from ⟨endneg.le, hg.le⟩)
  have hne : p₀ ≠ p := by intro h; rw [h, hp0] at hg; exact lt_irrefl _ hg
  exact ⟨p, ⟨lt_of_le_of_ne hp.1 hne, hp0⟩, fun q hq => anti.injOn hq.1.le hp.1 (hq.2.trans hp0.symm)⟩

end BallDensity
end
