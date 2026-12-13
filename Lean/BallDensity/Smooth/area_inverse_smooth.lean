import BallDensity.Smooth.smoothInv

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
attribute [local fun_prop] Real.contDiff_arctan


-- C160
theorem area_inverse_smooth : ∀ l : ℝ, densityParam l → ContDiffOn ℝ ∞ (RB l) (Ioi (l*Real.pi)) ∧ ContDiffOn ℝ ∞ (RC l) (Ioi 0) := by
  intro l hl
  obtain ⟨a,b,_⟩ := area_radius_equiv l hl
  obtain ⟨ha,_,hb,_⟩ := endpoint_values l hl
  refine ⟨smoothInv a ha ?_ (fun r hr => (radius_partial_pos l r hl hr).1),
    smoothInv b hb ?_ (fun r hr => (radius_partial_pos l r hl hr).2)⟩
  · unfold areaB seg alpha beta; fun_prop
  · unfold areaC seg angleC; fun_prop

end BallDensity
end
