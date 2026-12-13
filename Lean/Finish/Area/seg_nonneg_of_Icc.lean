import Finish.Area.weightedArea_split_finite

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000

lemma seg_nonneg_of_Icc (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi) :
    0 ≤ seg t := by
  by_cases h0 : t = 0
  · simp [h0, seg_zero]
  · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
    have hmono := seg_strictMono ⟨le_rfl, Real.pi_pos.le⟩ ht hpos
    rw [seg_zero] at hmono
    exact hmono.le

end BallDensity.Finish
end
