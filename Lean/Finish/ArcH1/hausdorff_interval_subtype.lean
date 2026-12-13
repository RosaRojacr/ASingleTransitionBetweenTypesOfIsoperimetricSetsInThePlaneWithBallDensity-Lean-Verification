import Mathlib
import Finish.ArcMetric.circlePoint_interval_bilipschitz
import Finish.ArcMeasure.circlePoint_dist_bounds

noncomputable section
namespace BallDensity.Finish

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- Hausdorff 1-measure of a closed real interval, transferred from its subtype
by the isometric inclusion and the real-line normalization. -/
theorem hausdorff_interval_subtype (a b : ℝ) :
    Measure.hausdorffMeasure 1 (Set.univ : Set (Set.Icc a b)) = ENNReal.ofReal (b - a) := by
  let f : Set.Icc a b → ℝ := Subtype.val
  have hf : Isometry f := fun x y => rfl
  have himage : f '' (Set.univ : Set (Set.Icc a b)) = Set.Icc a b := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
  calc
    Measure.hausdorffMeasure 1 (Set.univ : Set (Set.Icc a b)) =
        Measure.hausdorffMeasure 1 (f '' (Set.univ : Set (Set.Icc a b))) := by
      symm
      exact hf.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1)) _
    _ = ENNReal.ofReal (b - a) := by
      rw [himage, hausdorffMeasure_real, Real.volume_Icc]

end BallDensity.Finish
end
