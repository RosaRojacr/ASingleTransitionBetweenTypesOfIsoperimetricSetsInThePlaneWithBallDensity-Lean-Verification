import BallDensity.Tips.B_contact_contains

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C098
theorem C_orthogonal : ∀ R : ℝ, 0 < R → ‖centerC R‖ ^ 2 = 1 + R ^ 2 ∧ (R - 1) ^ 2 < ‖centerC R‖ ^ 2 ∧ ‖centerC R‖ ^ 2 < (R + 1) ^ 2 ∧ Ctip R 1 ≠ Ctip R (-1) ∧ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerC R) R = {Ctip R 1, Ctip R (-1)} ∧ ∀ P ∈ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerC R) R, inner ℝ P (P - centerC R) = 0 := by
  intro R hr
  obtain ⟨a,b⟩ := contact_geometry.2 R hr
  let d := Real.sqrt (1+R^2)
  have hd : 0 < d := by unfold d; positivity
  have ds : d^2 = 1+R^2 := Real.sq_sqrt (by positivity)
  have u : (1/d)^2 + (R/d)^2 = 1 := by field_simp; linarith
  have hv : (1/d-d)^2 + (R/d)^2 = R^2 := by
    linarith only [u,ds,div_mul_cancel₀ (1:ℝ) hd.ne']
  have t := tips _ _ d _ (by positivity) hr u hv b.1
  refine ⟨a,by rw [a];linarith,by rw [a];linarith,?_,?_,fun p h => by simpa using b.2 p h⟩
  · simpa [Ctip, d,neg_div] using t.1
  · simpa [Ctip, d,neg_div,contacts,centerC] using t.2

end BallDensity

end
