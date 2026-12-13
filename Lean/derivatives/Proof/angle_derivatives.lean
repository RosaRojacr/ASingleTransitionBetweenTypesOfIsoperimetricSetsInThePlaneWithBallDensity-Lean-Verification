import Mathlib
import BallDensity.Segment.circularSegment_area_sample_angles

noncomputable section

namespace BallDensity

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C140
 theorem angle_derivatives : ∀ (l R : ℝ), densityParam l → 0 < R →
    HasDerivAt (beta l) (-(sineA l) / discr l R) R ∧
    HasDerivAt angleC (-1 / (1 + R ^ 2)) R := by
  intro l R hl hR
  have hs : 0 < sineA l := (angle_constants l hl).2.2.2.2.1
  have hsne : sineA l ≠ 0 := ne_of_gt hs
  have hbeta : HasDerivAt (beta l)
      (-(sineA l) / ((R - l) ^ 2 + (sineA l) ^ 2)) R := by
    unfold beta
    convert (hasDerivAt_const R (Real.pi / 2)).sub
      ((Real.hasDerivAt_arctan ((R - l) / sineA l)).comp R
        (((hasDerivAt_id R).sub (hasDerivAt_const R l)).div_const (sineA l))) using 1
    · funext x
      simp [Function.comp_def]
    · field_simp
      <;> ring
  have hd := (discriminant_positive l R hl).1
  rw [← hd] at hbeta
  exact ⟨hbeta, by
    unfold angleC
    convert (hasDerivAt_const R (Real.pi / 2)).sub (Real.hasDerivAt_arctan R) using 1 <;> norm_num <;> ring⟩

end BallDensity
end
