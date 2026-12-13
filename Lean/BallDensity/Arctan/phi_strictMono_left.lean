import BallDensity.Arctan.phi_lt_y

noncomputable section
namespace BallDensity
open Set Real
open scoped Interval


-- C169
 theorem phi_strictMono_left : ∀ y : ℝ, 0 < y →
    StrictMonoOn (fun x : ℝ => phi x y) (Set.Ioi 0) := by
  intro y hy x₁ hx₁ x₂ hx₂ h12
  have hx₁' : 0 < x₁ := by simpa using hx₁
  have hx₂' : 0 < x₂ := by simpa using hx₂
  change phi x₁ y < phi x₂ y
  rw [phi_integral x₁ y hx₁' hy, phi_integral x₂ y hx₂' hy]
  have hcont₁ : ContinuousOn (fun u : ℝ => x₁ ^ 2 / (x₁ ^ 2 + u ^ 2)) (Icc 0 y) := by
    apply ContinuousOn.div
    · exact continuousOn_const
    · exact continuousOn_const.add (continuousOn_id.pow 2)
    · intro u hu
      positivity
  have hcont₂ : ContinuousOn (fun u : ℝ => x₂ ^ 2 / (x₂ ^ 2 + u ^ 2)) (Icc 0 y) := by
    apply ContinuousOn.div
    · exact continuousOn_const
    · exact continuousOn_const.add (continuousOn_id.pow 2)
    · intro u hu
      positivity
  have hxsq : x₁ ^ 2 < x₂ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h12) (add_pos hx₁' hx₂')]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hy hcont₁ hcont₂
  · intro u hu
    have hu0 : 0 < u := hu.1
    have hlt : x₁ ^ 2 / (x₁ ^ 2 + u ^ 2) < x₂ ^ 2 / (x₂ ^ 2 + u ^ 2) := by
      apply (div_lt_div_iff₀ (by positivity : 0 < x₁ ^ 2 + u ^ 2)
        (by positivity : 0 < x₂ ^ 2 + u ^ 2)).2
      nlinarith [mul_lt_mul_of_pos_right hxsq (sq_pos_of_pos hu0)]
    exact hlt.le
  · exact ⟨y, ⟨le_of_lt hy, le_rfl⟩, by
      apply (div_lt_div_iff₀ (by positivity : 0 < x₁ ^ 2 + y ^ 2)
        (by positivity : 0 < x₂ ^ 2 + y ^ 2)).2
      nlinarith [mul_lt_mul_of_pos_right hxsq (sq_pos_of_pos hy)]⟩

end BallDensity
end
