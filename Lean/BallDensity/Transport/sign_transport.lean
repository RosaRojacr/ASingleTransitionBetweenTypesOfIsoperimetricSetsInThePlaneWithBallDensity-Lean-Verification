import Mathlib
import BallDensity.Geometry.finite_weighted_mass_iff
import BallDensity.Data.discriminant_positive

noncomputable section
namespace BallDensity
open Set Real Filter

/-- Lemma 3, after supplying the two C radii at common perimeter and common area.
The equalities are the realization obligations, not definitions of geometric profiles. -/
theorem sign_transport (l v x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : StrictMonoOn (areaC l) (Ici 0)) (hP : StrictMonoOn (perimC l) (Ici 0))
    (hxP : perimC l x = profileB l v) (hyA : areaC l y = v) (hyP : perimC l y = profileC l v) :
    Real.sign (v - areaC l x) = Real.sign (profileC l v - profileB l v) := by
  rw [← hxP, ← hyP, ← hyA]
  rcases lt_trichotomy x y with h | h | h
  · rw [Real.sign_of_pos (sub_pos.mpr (hA hx hy h)), Real.sign_of_pos (sub_pos.mpr (hP hx hy h))]
  · rw [h, sub_self, sub_self]
  · rw [Real.sign_of_neg (sub_neg.mpr (hA hy hx h)), Real.sign_of_neg (sub_neg.mpr (hP hy hx h))]

end BallDensity
end
