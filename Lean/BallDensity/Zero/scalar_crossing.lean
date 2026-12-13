import BallDensity.Zero.unique_perimeter_zero

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- A transition of the explicit area functions. No identification with infima is used. -/
theorem scalar_crossing (l : ℝ) (hl : densityParam l) :
    l * Real.pi < transitionArea l ∧ transitionArea l = areaC l (rC l (pZero l)) ∧
    0 < rB l (pZero l) ∧ rB l (pZero l) < rC l (pZero l) := by
  obtain ⟨_,hp,hg,_⟩ := unique_perimeter_zero l hl
  have hx := ((perim_inverse_eq l hl).2.2.2.2 _ hp).1
  refine ⟨?_,sub_eq_zero.mp hg,hx,radius_order l _ hl hp⟩
  exact (endpoint_values l hl).1 ▸ (radius_strictMono l hl).2.1 (mem_Ici.mpr le_rfl) hx.le hx

end BallDensity

end
