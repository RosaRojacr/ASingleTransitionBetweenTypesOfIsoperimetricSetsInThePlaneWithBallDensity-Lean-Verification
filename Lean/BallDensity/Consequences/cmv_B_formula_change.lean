import BallDensity.Consequences.B_arcs_null_ends

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C134
theorem cmv_B_formula_change : ∀ l R : ℝ, densityParam l → 0 < R → let t := beta l R; let u := alpha l R; R = Real.sin u / Real.sin t ∧ perimB l R = 2*((Real.pi-t)*R + l*u) ∧ areaB l R = R^2*(Real.pi-t+Real.sin t*Real.cos t)+u-Real.sin u*Real.cos u-(1-l)*Real.pi := by
  intro l R hl hr t u
  refine ⟨(B_triangle l R hl hr).2.2.2.2.2,rfl,?_⟩
  unfold areaB seg t u; ring

end BallDensity
end
