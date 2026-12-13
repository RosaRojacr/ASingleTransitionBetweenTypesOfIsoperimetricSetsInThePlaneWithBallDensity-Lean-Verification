import BallDensity.Smooth.perimeter_inverse_regular

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
attribute [local fun_prop] Real.contDiff_arctan


-- C184
theorem common_area_regular : ∀ l : ℝ, densityParam l → ContinuousOn (commonAreaDiff l) (Ici (p0 l)) ∧ ContDiffOn ℝ ∞ (commonAreaDiff l) (Ioi (p0 l)) := by
  intro l hl
  obtain ⟨_,_,a,b⟩ := perimeter_inverse_regular l hl
  have ha : ContDiff ℝ ∞ (areaB l) := by unfold areaB seg alpha beta; fun_prop
  have hb : ContDiff ℝ ∞ (areaC l) := by unfold areaC seg angleC; fun_prop
  exact ⟨G_continuous l hl,(ha.comp_contDiffOn a).sub (hb.comp_contDiffOn b)⟩

end BallDensity

end
