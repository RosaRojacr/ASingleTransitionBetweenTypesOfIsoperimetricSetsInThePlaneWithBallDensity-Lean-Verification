import Mathlib
import BallDensity.ContractCheck
import Next.ArcCut.frontier_repC_eq_arcs
import Next.Sweeps.Ctip_mem_unitSweep

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- On a short arc, the standard scalar chord expression `2*r*sin(d/2)` is
bounded below by `2/π` times its arc-length parameter. -/
theorem arcChord_lower (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hdπ : d ≤ Real.pi) :
    (2 / Real.pi) * r * d ≤ 2 * r * Real.sin (d / 2) := by
  have hs := Real.mul_le_sin (show 0 ≤ d / 2 by linarith)
    (show d / 2 ≤ Real.pi / 2 by linarith)
  calc
    (2 / Real.pi) * r * d = (2 * r) * ((2 / Real.pi) * (d / 2)) := by ring
    _ ≤ (2 * r) * Real.sin (d / 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2 * r * Real.sin (d / 2) := by ring

end BallDensity
end
