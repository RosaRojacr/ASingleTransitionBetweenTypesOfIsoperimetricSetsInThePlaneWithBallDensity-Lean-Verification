import BallDensity.Segment.seg_semicircle

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal


-- C080
 theorem seg_pi : seg Real.pi = Real.pi := by
  simp [seg]

end BallDensity
end
