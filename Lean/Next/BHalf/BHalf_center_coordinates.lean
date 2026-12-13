import Next.BHalf.BHalf_norm_sq

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem BHalf_center_coordinates (l R : ℝ) :
    centerB l R 0 = Real.sqrt (discr l R) ∧ centerB l R 1 = 0 := by
  have hrad : R ^ 2 + 1 - 2 * l * R = discr l R := by
    unfold discr
    ring
  constructor
  · simp [centerB, e1, hrad]
  · simp [centerB, e1]

end BallDensity
end
