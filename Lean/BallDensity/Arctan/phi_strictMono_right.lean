import BallDensity.Arctan.phi_strictMono_left

noncomputable section
namespace BallDensity
open Set Real
open scoped Interval


-- C170
 theorem phi_strictMono_right : ∀ x : ℝ, 0 < x →
    StrictMonoOn (phi x) (Set.Ioi 0) := by
  intro x hx y₁ hy₁ y₂ hy₂ h12
  unfold phi
  refine mul_lt_mul_of_pos_left ?_ hx
  exact Real.arctan_strictMono (div_lt_div_of_pos_right h12 hx)

end BallDensity

end
