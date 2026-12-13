import BallDensity.Segment.seg_supp

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal


-- C078
 theorem seg_zero : seg 0 = 0 := by
  simp [seg]

end BallDensity
end
