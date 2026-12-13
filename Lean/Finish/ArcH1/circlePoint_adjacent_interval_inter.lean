import Finish.ArcH1.circlePoint_injective_on_Icc

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- Adjacent closed angular intervals on an arc shorter than a full turn
have image intersection exactly their shared endpoint. -/
theorem circlePoint_adjacent_interval_inter
    (c : Plane) (r s a b d : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1)
    (hab : a ≤ b) (hbd : b ≤ d) (hwidth : d - a < 2 * Real.pi) :
    (circlePoint c r s '' Set.Icc a b) ∩
      (circlePoint c r s '' Set.Icc b d) = {circlePoint c r s b} := by
  ext p
  constructor
  · rintro ⟨hleft, hright⟩
    rcases hleft with ⟨θ, hθ, rfl⟩
    rcases hright with ⟨φ, hφ, hEq⟩
    have hθ' : θ ∈ Set.Icc a d := ⟨hθ.1, le_trans hθ.2 hbd⟩
    have hφ' : φ ∈ Set.Icc a d := ⟨le_trans hab hφ.1, hφ.2⟩
    have hparam := circlePoint_injective_on_Icc c r s a d hr hs hwidth θ hθ' φ hφ'
      hEq.symm
    rw [← hparam] at hφ
    have hθb : θ = b := le_antisymm hθ.2 hφ.1
    exact Set.mem_singleton_iff.mpr (congrArg (circlePoint c r s) hθb)
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    constructor
    · exact ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    · exact ⟨b, ⟨le_rfl, hbd⟩, rfl⟩

#print axioms circlePoint_adjacent_interval_inter

end BallDensity.Finish
end
