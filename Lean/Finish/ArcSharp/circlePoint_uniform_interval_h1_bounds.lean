import Finish.ArcSharp.closedSweep_h1_zero_checked

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The local H1 comparison, with one radius that works for every interval.
This lets a single additive mesh use the same sharp constants throughout. -/
theorem circlePoint_uniform_interval_h1_bounds
    (ε r : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hr : 0 < r)
    (c : Plane) (s : ℝ) (hs : s ^ 2 = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧
      ∀ a b : ℝ, a ≤ b → b - a ≤ δ →
        Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) ≤
            (r.toNNReal : ℝ≥0∞) ^ (1 : ℝ) * ENNReal.ofReal (b - a) ∧
          ENNReal.ofReal (b - a) ≤
            ENNReal.ofNNReal ((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹) ^ (1 : ℝ) *
              Measure.hausdorffMeasure 1 (circlePoint c r s '' Set.Icc a b) := by
  obtain ⟨δ, hδ, hδπ, hinterval⟩ :=
    circlePoint_interval_bilipschitz ε r hε0 hε1 hr c s hs
  refine ⟨δ, hδ, hδπ, ?_⟩
  intro a b hab hwidth
  obtain ⟨hLip, hAnti⟩ := hinterval a b hab hwidth
  have hsource : Measure.hausdorffMeasure 1 (Set.univ : Set (Set.Icc a b)) =
      ENNReal.ofReal (b - a) := hausdorff_interval_subtype a b
  have himage :
      (fun x : Set.Icc a b => circlePoint c r s x.1) '' Set.univ =
        circlePoint c r s '' Set.Icc a b := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩
  have hupper := hLip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
  have hlower := hAnti.le_hausdorffMeasure_image
    (by norm_num : (0 : ℝ) ≤ 1) (Set.univ : Set (Set.Icc a b))
  constructor
  · rw [hausdorffMeasure_real, Real.volume_Icc] at hupper
    exact hupper
  · rw [hsource, himage] at hlower
    exact hlower

#print axioms circlePoint_uniform_interval_h1_bounds

end BallDensity.Finish
end
