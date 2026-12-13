import BallDensity.Segment.seg_zero

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal


-- C079
 theorem seg_semicircle : seg (Real.pi / 2) = Real.pi / 2 := by
  simp [seg]

end BallDensity
end
