import Paper.Distinct.rot_origin

namespace BallDensity.Paper
open Set MeasureTheory


/-- A type-B and a type-C candidate cannot agree modulo null sets after any rotations. -/
theorem distinct : ContractCheck.targetC242 := by
  intro l R S _ _ hS
  rw [Set.disjoint_left]
  intro E hB hC
  obtain ⟨t, ht⟩ := hB
  obtain ⟨u, hu⟩ := hC
  have hunit : rot t '' unitDisk = unitDisk := by
    change rot t '' Metric.ball (0 : Plane) 1 = Metric.ball 0 1
    rw [rot_image_ball, rot_origin]
  have hInside : unitDisk ⊆ rot t '' repB l R := by
    calc
      unitDisk = rot t '' unitDisk := hunit.symm
      _ ⊆ rot t '' repB l R := Set.image_mono Set.subset_union_left
  have hCenterSq := (ContractCheck.C098 S hS).1
  have hGap : S < ‖centerC S‖ := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hS.le (norm_nonneg (centerC S)))
    nlinarith only [hprod, hCenterSq]
  have hDist : dist (0 : Plane) (rot u (centerC S)) = ‖centerC S‖ := by
    have hIso := (ContractCheck.C051 u Set.univ).1
    simpa only [rot_origin, dist_zero_left] using Isometry.dist_eq hIso 0 (centerC S)
  let r := min 1 (‖centerC S‖ - S)
  have hr : 0 < r := lt_min (by norm_num) (sub_pos.mpr hGap)
  have hBallB : Metric.ball (0 : Plane) r ⊆ rot t '' repB l R :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hInside
  have hBallC : ∀ x ∈ Metric.ball (0 : Plane) r, x ∉ rot u '' repC S := by
    intro x hx hxC
    rw [repC, rot_image_ball, Metric.mem_ball] at hxC
    have hx0 : dist x 0 < ‖centerC S‖ - S :=
      (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    have hTriangle := dist_triangle (0 : Plane) x (rot u (centerC S))
    rw [hDist, dist_comm (0 : Plane) x] at hTriangle
    linarith
  have hAgree : AEset (rot t '' repB l R) (rot u '' repC S) := by
    filter_upwards [ht, hu] with x hxB hxC
    exact hxB.symm.trans hxC
  rw [AEset, MeasureTheory.ae_iff] at hAgree
  have hNull : (volume : Measure Plane) (Metric.ball 0 r) ≤ 0 := by
    calc
      _ ≤ (volume : Measure Plane) {x | ¬(x ∈ rot t '' repB l R ↔ x ∈ rot u '' repC S)} :=
        MeasureTheory.measure_mono fun x hx hSame => hBallC x hx (hSame.mp (hBallB hx))
      _ = 0 := hAgree
  exact (not_le_of_gt (Metric.measure_ball_pos (volume : Measure Plane) 0 hr)) hNull

#print axioms distinct
end BallDensity.Paper
