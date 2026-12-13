import BallDensity.StrictC.perimC_sq_gt

noncomputable section
namespace BallDensity
open Set Real


/-- C193 still requires a geometric realization at each positive volume. -/
theorem strict_of_realization (l v R : ℝ) (hl : densityParam l) (hv : 0 < v)
    (hr : 0 < R) (ha : areaC l R = v) (hp : perimC l R = profileC l v) :
    2 * Real.sqrt (Real.pi*l*v) < profileC l v := by
  have h := perimC_sq_gt l R hl hr
  rw [ha, hp] at h
  have hl0 := hl.1
  have p := strict_perimC_lower l R hl hr
  rw [hp] at p
  have hπ := Real.pi_pos
  have pos : 0 < profileC l v := lt_trans (by positivity) p
  have hs := Real.sq_sqrt (show 0 ≤ Real.pi*l*v by positivity)
  nlinarith
end BallDensity

end
