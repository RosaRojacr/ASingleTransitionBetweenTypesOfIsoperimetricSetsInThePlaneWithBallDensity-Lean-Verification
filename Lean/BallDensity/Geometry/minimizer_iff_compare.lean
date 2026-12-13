import BallDensity.Geometry.valueSet_bddBelow

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C061
 theorem minimizer_iff_compare : ∀ (l v : ℝ) (E : Set Plane), (0 < l ∧ l < 1) → (minimizer l v E ↔ admissible E ∧ weightedArea l E = v ∧ ∀ F : Set Plane, admissible F → weightedArea l F = v → weightedPerimeter l E ≤ weightedPerimeter l F) := by
  intro l v E hl
  unfold minimizer isopProfile
  constructor
  · rintro ⟨hE, hArea, hPerimeter⟩
    refine ⟨hE, hArea, ?_⟩
    intro F hF hAreaF
    have hMem : weightedPerimeter l F ∈ values l v Set.univ :=
      ⟨F, Set.mem_univ F, hF, hAreaF, rfl⟩
    calc
      weightedPerimeter l E = sInf (values l v Set.univ) := hPerimeter
      _ ≤ weightedPerimeter l F :=
        csInf_le (valueSet_bddBelow l v Set.univ hl) hMem
  · rintro ⟨hE, hArea, hCompare⟩
    refine ⟨hE, hArea, ?_⟩
    apply le_antisymm
    · apply le_csInf
      · exact ⟨weightedPerimeter l E, ⟨E, Set.mem_univ E, hE, hArea, rfl⟩⟩
      · intro p hp
        rcases hp with ⟨F, hF, hFadmissible, hAreaF, hPerimeterF⟩
        rw [← hPerimeterF]
        exact hCompare F hFadmissible hAreaF
    · exact csInf_le (valueSet_bddBelow l v Set.univ hl)
        ⟨E, Set.mem_univ E, hE, hArea, rfl⟩

end BallDensity
end
