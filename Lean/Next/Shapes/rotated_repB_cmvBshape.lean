import Next.Shapes.repB_isConnected

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- A positive-radius rotated B representative satisfies the CMV boundary shape. -/
theorem rotated_repB_cmvBshape
    (l R t : ℝ) (hl : densityParam l) (hR : 0 < R) :
    cmvBshape l (rot t '' repB l R) := by
  rcases (contact_geometry.1 l R hl hR) with ⟨_, _, hlaw, hunit⟩
  let c : Plane := rot t (centerB l R)
  have hzero : rot t (0 : Plane) = 0 := by
    ext i
    fin_cases i <;> simp [rot]
  have hU : rot t '' unitDisk = unitDisk := by
    change rot t '' Metric.ball (0 : Plane) 1 = Metric.ball 0 1
    rw [rot_image_ball, hzero]
  have hImage : rot t '' repB l R =
      Metric.ball (0 : Plane) 1 ∪ Metric.ball c R := by
    rw [repB, image_union, hU, rot_image_ball]
    rfl
  have hopen : IsOpen (rot t '' repB l R) := by
    rw [hImage]
    exact Metric.isOpen_ball.union Metric.isOpen_ball
  have hconn : IsConnected (rot t '' repB l R) := by
    simpa [hImage] using
      (repB_isConnected l R hl hR).image (rot t)
        ((rotation_geometric t Set.univ).1.continuous.continuousOn)
  have hbounded : Bornology.IsBounded (rot t '' repB l R) := by
    rw [hImage]
    exact isBounded_ball.union isBounded_ball
  have hunit : unitDisk ⊆ rot t '' repB l R := by
    intro x hx
    rw [← hU] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨y, hunit hy, rfl⟩
  have hfront : frontier (rot t '' repB l R) =
      (Metric.sphere 0 1 \ Metric.ball c R) ∪
        (Metric.sphere c R \ unitDisk) := by
    rw [hImage, frontier_union_of_isOpen Metric.isOpen_ball Metric.isOpen_ball,
      frontier_ball 0 (by norm_num : (1 : ℝ) ≠ 0), frontier_ball c hR.ne']
    simp [unitDisk]
  refine ⟨hopen, hconn, hbounded, hunit, ?_⟩
  exact ⟨c, R, hR, by simpa [c] using rot_contactLaw t (centerB l R) R l hlaw, hfront⟩

end BallDensity
end
