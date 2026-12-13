import BallDensity.Arctan.phi_integral

noncomputable section
namespace BallDensity
open Set Real
open scoped Interval


-- C168
 theorem phi_lt_y : ∀ (x y : ℝ), 0 < x → 0 < y → phi x y < y := by
  intro x y hx hy
  unfold phi
  have hratio : 0 < y / x := div_pos hy hx
  calc
    x * Real.arctan (y / x) < x * (y / x) :=
      mul_lt_mul_of_pos_left (Real.arctan_lt_self hratio) hx
    _ = y := by field_simp

end BallDensity
end
