import BallDensity.Calculus.bproduct

noncomputable section
namespace BallDensity
open Set Real Filter
open scoped Topology


theorem pd (l R : ℝ) (hl : densityParam l) (hr : 0 < R) :
    HasDerivAt (perimB l) (2 * (Real.pi - seg (beta l R))) R ∧
    HasDerivAt (perimC l) (2 * (Real.pi - (1-l)*seg (angleC R))) R := by
  obtain ⟨hb, hc⟩ := angle_derivatives l R hl hr
  have eq := bproduct l R hl hr
  rw [hb.deriv] at eq
  constructor
  · have d := (((hb.const_sub Real.pi).mul (hasDerivAt_id' R)).add
      ((hb.add_const (angleA l)).const_mul l)).const_mul 2
    apply d.congr_deriv
    rw [seg, ← eq]
    ring
  · have d := (((hasDerivAt_id' R).const_mul 2).mul ((hc.const_mul (1-l)).const_sub Real.pi))
    apply d.congr_deriv
    rw [seg, (b_sincos R hr).2]
    ring

end BallDensity
end
