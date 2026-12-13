import BallDensity.Inverse.beta_inverse

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


-- C105
theorem beta_radius_antiEquiv : ∀ l : ℝ, densityParam l →
    StrictAntiOn (radiusOfBeta l) (Set.Ioc 0 (Real.pi - angleA l)) ∧
    Set.BijOn (radiusOfBeta l) (Set.Ioc 0 (Real.pi - angleA l)) (Set.Ici 0) ∧
    radiusOfBeta l (Real.pi - angleA l) = 0 ∧ Tendsto (radiusOfBeta l) (𝓝[>] 0) atTop ∧
    ∀ t ∈ Set.Ioc 0 (Real.pi - angleA l), HasDerivAt (radiusOfBeta l) (-(sineA l) / (Real.sin t) ^ 2) t ∧
      -(sineA l) / (Real.sin t) ^ 2 < 0 := by
  intro l hl
  obtain ⟨he, right, left⟩ := beta_inverse l hl
  have anti := beta_anti l hl
  have dec : StrictAntiOn (radiusOfBeta l) (Ioc 0 (Real.pi - angleA l)) := by
    intro x hx y hy hxy
    rw [← anti.lt_iff_gt, left x hx, left y hy]
    exact hxy
  refine ⟨dec, ⟨?_, dec.injOn, ?_⟩, radiusOfBeta_endpoint_zero l hl, ?_, ?_⟩
  · intro t ht
    change 0 ≤ radiusOfBeta l t
    rw [← anti.le_iff_ge, left t ht, he]
    exact ht.2
  · intro R hR
    exact ⟨beta l R, (right R hR).2.1, (right R hR).2.2.2.2⟩
  · apply tendsto_atTop.2
    intro b
    have ht := (right (max b 0) (le_max_right _ _)).2.1
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht.1).filter_mono nhdsWithin_le_nhds] with t h₀ h
    have hmem : t ∈ Ioc 0 (Real.pi - angleA l) := ⟨h₀, h.le.trans ht.2⟩
    have hb := dec hmem ht h
    rw [(right (max b 0) (le_max_right _ _)).2.2.2.2] at hb
    exact (le_max_left _ _).trans hb.le
  · intro t ht
    have hs := (radiusOfBeta_eq l t hl ht).1
    exact ⟨radiusOfBeta_deriv_at l t hl hs,
      div_neg_of_neg_of_pos (neg_neg_of_pos (angle_constants l hl).2.2.2.2.1) (sq_pos_of_pos hs)⟩

end BallDensity
end
