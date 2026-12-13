import BallDensity.Segment.seg_deriv

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal


-- C077
 theorem seg_supp : ∀ t : ℝ, seg (Real.pi - t) = Real.pi - seg t := by
  intro t
  rw [seg, seg, Real.sin_pi_sub, Real.cos_pi_sub]
  ring

end BallDensity
end
