import BallDensity.RayInverse.p0_pos

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C181
theorem perim_inverse_eq : ∀ l : ℝ, densityParam l → (∀ p : ℝ, p0 l ≤ p → perimB l (rB l p) = p ∧ perimC l (rC l p) = p) ∧ (∀ R : ℝ, 0 ≤ R → rB l (perimB l R) = R ∧ rC l (perimC l R) = R) ∧ rB l (p0 l) = 0 ∧ 0 < rC l (p0 l) ∧ (∀ p : ℝ, p0 l < p → 0 < rB l p ∧ 0 < rC l p) := by
  intro l hl
  obtain ⟨a,b,_⟩ := perimeter_radius_equiv l hl
  obtain ⟨_,ha,_,hb,_⟩ := endpoint_values l hl
  have h0 := p0_pos l hl
  refine ⟨fun p hp => ⟨(inv_spec a hp).2,(inv_spec b (h0.le.trans hp)).2⟩,
    fun r hr => ⟨inv_cancel a hr,inv_cancel b hr⟩,?_,inv_pos b hb h0,
    fun p hp => ⟨inv_pos a ha hp,inv_pos b hb (h0.trans hp)⟩⟩
  unfold p0
  exact ha ▸ inv_cancel a (le_refl 0)

end BallDensity
end
