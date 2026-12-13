import BallDensity.RayInverse.inv_cont

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C157
theorem profile_area_inverses : ∀ l : ℝ, densityParam l → (∀ v : ℝ, l*Real.pi ≤ v → 0 ≤ RB l v ∧ areaB l (RB l v) = v) ∧ (∀ v : ℝ, 0 ≤ v → 0 ≤ RC l v ∧ areaC l (RC l v) = v) ∧ (∀ R : ℝ, 0 ≤ R → RB l (areaB l R) = R ∧ RC l (areaC l R) = R) ∧ RB l (l*Real.pi) = 0 ∧ (∀ v : ℝ, l*Real.pi < v → 0 < RB l v) ∧ (∀ v : ℝ, 0 < v → 0 < RC l v) := by
  intro l hl
  obtain ⟨a,b,_⟩ := area_radius_equiv l hl
  obtain ⟨ha,_,hb,_⟩ := endpoint_values l hl
  refine ⟨fun v hv => inv_spec a hv,fun v hv => inv_spec b hv,
    fun r hr => ⟨inv_cancel a hr, inv_cancel b hr⟩,?_,
    fun v hv => inv_pos a ha hv,fun v hv => inv_pos b hb hv⟩
  exact ha ▸ inv_cancel a (le_refl 0)

end BallDensity
end
