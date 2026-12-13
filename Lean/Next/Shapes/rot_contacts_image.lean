import Next.Shapes.rot_sub

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The pair of contact circles is carried to the pair about the rotated center. -/
theorem rot_contacts_image (t : ℝ) (c : Plane) (R : ℝ) :
    rot t '' contacts c R = contacts (rot t c) R := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    constructor
    · apply Metric.mem_sphere.mpr
      calc
        dist (rot t y) 0 = dist y 0 := by
          simpa [rot] using (rotation_geometric t Set.univ).1.dist_eq y 0
        _ = 1 := Metric.mem_sphere.mp hy.1
    · apply Metric.mem_sphere.mpr
      calc
        dist (rot t y) (rot t c) = dist y c :=
          (rotation_geometric t Set.univ).1.dist_eq y c
        _ = R := Metric.mem_sphere.mp hy.2
  · intro hx
    have hinv : rot t (rot (-t) x) = x := by
      simpa using (rotation_geometric (-t) Set.univ).2.1 x
    refine ⟨rot (-t) x, ?_, hinv⟩
    constructor
    · apply Metric.mem_sphere.mpr
      calc
        dist (rot (-t) x) 0 =
            dist (rot t (rot (-t) x)) (rot t 0) :=
          ((rotation_geometric t Set.univ).1.dist_eq (rot (-t) x) 0).symm
        _ = dist x 0 := by rw [hinv]; simp [rot]
        _ = 1 := Metric.mem_sphere.mp hx.1
    · apply Metric.mem_sphere.mpr
      calc
        dist (rot (-t) x) c =
            dist (rot t (rot (-t) x)) (rot t c) :=
          ((rotation_geometric t Set.univ).1.dist_eq (rot (-t) x) c).symm
        _ = dist x (rot t c) := by rw [hinv]
        _ = R := Metric.mem_sphere.mp hx.2

end BallDensity
end
