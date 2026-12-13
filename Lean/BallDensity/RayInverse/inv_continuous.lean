import BallDensity.RayInverse.perim_inverse_eq

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem inv_continuous (l : ℝ) (hl : densityParam l) :
    ContinuousOn (rB l) (Ici (p0 l)) ∧ ContinuousOn (rC l) (Ici (p0 l)) := by
  obtain ⟨a,b,_⟩ := perimeter_radius_equiv l hl
  exact ⟨inv_cont a, (inv_cont b).mono (Ici_subset_Ici.mpr (p0_pos l hl).le)⟩

end BallDensity
end
