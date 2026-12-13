import Finish.ArcH1.circlePoint_adjacent_interval_inter

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- The image of an interval split at an interior endpoint is the union
of the two closed subinterval images. -/
theorem circlePoint_adjacent_interval_image_union
    (c : Plane) (r s a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d) :
    circlePoint c r s '' Set.Icc a d =
      (circlePoint c r s '' Set.Icc a b) ∪
        (circlePoint c r s '' Set.Icc b d) := by
  ext p
  constructor
  · rintro ⟨θ, ⟨haθ, θd⟩, rfl⟩
    rcases le_total θ b with hθb | hbθ
    · exact Or.inl ⟨θ, ⟨haθ, hθb⟩, rfl⟩
    · exact Or.inr ⟨θ, ⟨hbθ, θd⟩, rfl⟩
  · intro hp
    rcases hp with hleft | hright
    · rcases hleft with ⟨θ, ⟨haθ, θb⟩, rfl⟩
      exact ⟨θ, ⟨haθ, le_trans θb hbd⟩, rfl⟩
    · rcases hright with ⟨θ, ⟨hbθ, θd⟩, rfl⟩
      exact ⟨θ, ⟨le_trans hab hbθ, θd⟩, rfl⟩

end BallDensity.Finish
end
