import Mathlib
import BallDensity.Triangle.B_triangle
import BallDensity.Rotation.rotation_geometric
import split.Proof.area_split

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C114
theorem B_arcs_null_ends : ∀ (l R : ℝ), densityParam l → 0 < R → H1 (contacts (centerB l R) R) = 0 ∧ BunitArc l R ∩ BouterArc l R = contacts (centerB l R) R := by
  intro l R hl hr
  constructor
  · rw [contacts,(B_two_intersections l R hl hr).2.2.2]
    have h (p : Plane) : H1 {p} = 0 := by simpa using length_normalization p p
    exact measure_union_null (h _) (h _)
  · ext x
    constructor
    · exact fun h => ⟨h.1.1,h.2.1⟩
    · intro h
      exact ⟨⟨h.1,by rw [mem_ball,mem_sphere.mp h.2];exact lt_irrefl _⟩,
        ⟨h.2,by rw [unitDisk,mem_ball,mem_sphere.mp h.1];exact lt_irrefl _⟩⟩

end BallDensity
end
