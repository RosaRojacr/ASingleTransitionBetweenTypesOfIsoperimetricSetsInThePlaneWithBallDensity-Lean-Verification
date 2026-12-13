import BallDensity.Calculus.trig_coordinates

noncomputable section
namespace BallDensity
open Set Real Filter
open scoped Topology


theorem bproduct (l R : ℝ) (hl : densityParam l) (hr : 0 < R) :
    (l - R) * deriv (beta l) R = Real.sin (beta l R) * Real.cos (beta l R) := by
  obtain ⟨_, _, hd, _, hs, hc, _⟩ := trig_coordinates l R hl hr.le
  rw [(angle_derivatives l R hl hr).1.deriv, hs, hc, div_mul_div_comm, ← sq, Real.sq_sqrt hd.le]
  ring

end BallDensity
end
