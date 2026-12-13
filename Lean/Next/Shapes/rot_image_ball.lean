import Next.Shapes.rot_contactLaw

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Rotating a disk is exactly the disk about the rotated center. -/
theorem rot_image_ball (t : ℝ) (c : Plane) (R : ℝ) :
    rot t '' Metric.ball c R = Metric.ball (rot t c) R := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Metric.mem_ball] at hy ⊢
    calc
      dist (rot t y) (rot t c) = dist y c :=
        (rotation_geometric t Set.univ).1.dist_eq y c
      _ < R := by simpa [Metric.mem_ball] using hy
  · intro hx
    have hinv : rot t (rot (-t) x) = x := by
      simpa using (rotation_geometric (-t) Set.univ).2.1 x
    refine ⟨rot (-t) x, ?_, hinv⟩
    rw [Metric.mem_ball] at hx ⊢
    calc
      dist (rot (-t) x) c =
          dist (rot t (rot (-t) x)) (rot t c) :=
        ((rotation_geometric t Set.univ).1.dist_eq (rot (-t) x) c).symm
      _ = dist x (rot t c) := by rw [hinv]
      _ < R := by simpa [Metric.mem_ball] using hx

end BallDensity
end
