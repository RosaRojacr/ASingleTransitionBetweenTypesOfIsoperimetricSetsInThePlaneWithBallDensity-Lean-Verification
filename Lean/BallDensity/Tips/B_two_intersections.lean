import BallDensity.Tips.tips

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C096
theorem B_two_intersections : ∀ (l R : ℝ), densityParam l → 0 < R → (R - 1) ^ 2 < ‖centerB l R‖ ^ 2 ∧ ‖centerB l R‖ ^ 2 < (R + 1) ^ 2 ∧ Btip l R 1 ≠ Btip l R (-1) ∧ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerB l R) R = {Btip l R 1, Btip l R (-1)} := by
  intro l R hl hr
  obtain ⟨ha,hb,hc,_⟩ := contact_geometry.1 l R hl hr
  refine ⟨ha,hb,?_⟩
  obtain ⟨_,_,hd,he,_,_,_,hs,_,hcos⟩ := trig_coordinates l R hl hr.le
  let d := Real.sqrt (discr l R)
  have pos : 0 < d := Real.sqrt_pos.mpr hd
  have hz := (angle_constants l hl).2.2.2.2.1
  have unit : (chordX l R)^2 + (R*sineA l/d)^2 = 1 := by
    have h : chordX l R = - Real.cos (alpha l R) := by rw [hcos,chordX,← neg_div];ring
    rw [h, neg_sq, show R*sineA l/d = _ from hs.symm, Real.cos_sq_add_sin_sq]
  have eq : chordX l R * d = 1 - l*R := div_mul_cancel₀ _ pos.ne'
  have second : (chordX l R-d)^2 + (R*sineA l/d)^2 = R^2 := by
    have sq : d^2 = R^2-2*l*R+1 := Real.sq_sqrt hd.le
    linarith only [eq,sq,unit]
  rw [he] at hc ⊢
  simpa [Btip, d, contacts,neg_div] using tips _ _ d _ (by positivity) hr unit second hc.1

end BallDensity
end
