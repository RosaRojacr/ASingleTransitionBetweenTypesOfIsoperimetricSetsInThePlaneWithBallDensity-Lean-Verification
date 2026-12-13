import Next.Shapes.rot_image_ball

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- A shared frontier and one common point identify connected open regions. -/
theorem connected_open_eq_of_same_frontier
    {E F : Set Plane}
    (hEopen : IsOpen E) (hFopen : IsOpen F)
    (hEconn : IsConnected E) (hFconn : IsConnected F)
    (hfront : frontier E = frontier F)
    (hEF : (E ∩ F).Nonempty) : E = F := by
  have subset_of_inter
      {A B : Set Plane} (hAopen : IsOpen A) (hBopen : IsOpen B)
      (hAconn : IsConnected A)
      (hABoundary : frontier A = frontier B)
      (hAB : (A ∩ B).Nonempty) : A ⊆ B := by
    have hAfront : ∀ x ∈ A, x ∉ frontier A := by
      intro x hx hxf
      have hxi : x ∈ interior A := by
        simpa [hAopen.interior_eq] using hx
      exact (Set.disjoint_left.mp (disjoint_interior_frontier (s := A)))
        hxi hxf
    have hcover : A ⊆ B ∪ (closure B)ᶜ := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · right
        intro hxc
        have hfb : x ∈ frontier B := by
          rw [frontier_eq_closure_inter_closure]
          exact ⟨hxc, subset_closure (by simpa using hxB)⟩
        apply hAfront x hx
        rw [hABoundary]
        exact hfb
    intro x hx
    by_contra hxB
    have hxOutside : x ∈ (closure B)ᶜ := by
      intro hxc
      have hfb : x ∈ frontier B := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hxc, subset_closure (by simpa using hxB)⟩
      apply hAfront x hx
      rw [hABoundary]
      exact hfb
    have hseparation := hAconn.isPreconnected B (closure B)ᶜ hBopen
      isClosed_closure.isOpen_compl hcover hAB ⟨x, hx, hxOutside⟩
    rcases hseparation with ⟨y, hyA, hy⟩
    exact hy.2 (subset_closure hy.1)
  have hFE : (F ∩ E).Nonempty := by
    rcases hEF with ⟨x, hxE, hxF⟩
    exact ⟨x, hxF, hxE⟩
  exact Set.Subset.antisymm
    (subset_of_inter hEopen hFopen hEconn hfront hEF)
    (subset_of_inter hFopen hEopen hFconn hfront.symm hFE)

end BallDensity
end
