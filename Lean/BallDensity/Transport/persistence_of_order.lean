import BallDensity.Transport.unique_zero_of_slope

noncomputable section
namespace BallDensity
open Set Real Filter


/-- The strict ordering alone suffices for the persistence assertion; it does not
assert that a crossing exists for the geometric profiles. -/
theorem persistence_of_order (l w u v : ℝ)
    (before : ∀ t ∈ Ioo (l * Real.pi) w, profileB l t < profileC l t)
    (after : ∀ t ∈ Ioi w, profileC l t < profileB l t)
    (hu : l * Real.pi < u) (huv : u < v) (h : profileC l u ≤ profileB l u) :
    profileC l v < profileB l v := by
  have hwu : w ≤ u := le_of_not_gt (fun hlt => h.not_gt (before u ⟨hu, hlt⟩))
  exact after v (hwu.trans_lt huv)

end BallDensity

end
