import BallDensity.Segment.seg_pi

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal


-- C081
 theorem seg_strictMono : StrictMonoOn seg (Set.Icc 0 Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
  · exact (continuous_id.sub (Real.continuous_sin.mul Real.continuous_cos)).continuousOn
  · intro x hx
    have hx' : 0 < x ∧ x < Real.pi := by simpa using hx
    rw [(seg_deriv x).deriv]
    exact mul_pos (by norm_num) (pow_pos (Real.sin_pos_of_pos_of_lt_pi hx'.1 hx'.2) _)

end BallDensity

noncomputable section

open Set Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

namespace BallDensity

end BallDensity
end
end
