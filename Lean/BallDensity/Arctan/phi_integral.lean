import Mathlib

noncomputable section

namespace BallDensity

open Set Real
open scoped Interval

-- C166
 def phi (x y : ℝ) : ℝ := x * Real.arctan (y / x)

-- C167
 theorem phi_integral : ∀ (x y : ℝ), 0 < x → 0 < y →
    phi x y = ∫ u in (0 : ℝ)..y, x ^ 2 / (x ^ 2 + u ^ 2) := by
  intro x y hx hy
  let F : ℝ → ℝ := fun u => x * Real.arctan (u / x)
  have hderiv (u : ℝ) : HasDerivAt F (x ^ 2 / (x ^ 2 + u ^ 2)) u := by
    convert ((Real.hasDerivAt_arctan (u / x)).comp u
      ((hasDerivAt_id u).div_const x)).const_mul x using 1
    · funext v
      simp [F, div_eq_mul_inv]
    · field_simp [hx.ne']
  have hcontF : ContinuousOn F (Icc 0 y) := by
    intro u hu
    exact (hderiv u).continuousAt.continuousWithinAt
  have hcontI : ContinuousOn (fun u : ℝ => x ^ 2 / (x ^ 2 + u ^ 2)) (Icc 0 y) := by
    apply ContinuousOn.div
    · exact continuousOn_const
    · exact continuousOn_const.add (continuousOn_id.pow 2)
    · intro u hu
      positivity
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.le hcontF
    (fun u _ => hderiv u) (hcontI.intervalIntegrable_of_Icc hy.le)
  simpa [F, phi] using hFTC.symm

end BallDensity
end
