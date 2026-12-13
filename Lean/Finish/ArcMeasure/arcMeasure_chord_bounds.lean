import Mathlib
import BallDensity.ContractCheck
import Next.Lengths.arcChord_bounds

noncomputable section
namespace BallDensity.Finish

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- The checked chord estimates available for the circular-sweep argument.
This deliberately records scalar estimates only; it is not a Hausdorff-length formula. -/
theorem arcMeasure_chord_bounds (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hdπ : d ≤ Real.pi) :
    (2 / Real.pi) * r * d ≤ 2 * r * Real.sin (d / 2) ∧
      2 * r * Real.sin (d / 2) ≤ r * d :=
  ⟨BallDensity.arcChord_lower r d hr hd hdπ,
    BallDensity.arcChord_upper r d hr hd⟩

end BallDensity.Finish
end
