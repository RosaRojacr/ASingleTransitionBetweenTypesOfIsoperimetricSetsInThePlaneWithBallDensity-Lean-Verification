import Next.Shapes.representativeC_iff

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Exact characterization of the B rotation family from its CMV shape. -/
theorem representativeB_iff (l : ℝ) (E : Set Plane)
    (hl : 0 < l ∧ l < 1) :
    E ∈ familyB l ↔ E = unitDisk ∨ cmvBshape l E := by
  have hparam : densityParam l := by simpa [densityParam] using hl
  constructor
  · rintro ⟨R, hR, t, hE⟩
    rcases le_iff_eq_or_lt.mp hR with hR0 | hRpos
    · left
      subst R
      have hU : rot t '' unitDisk = unitDisk := by
        change rot t '' Metric.ball (0 : Plane) 1 = Metric.ball 0 1
        rw [rot_image_ball]
        have hzero : rot t (0 : Plane) = 0 := by
          ext i
          fin_cases i <;> simp [rot]
        rw [hzero]
      calc
        E = rot t '' repB l 0 := hE
        _ = rot t '' unitDisk := by rw [EB_endpoint]
        _ = unitDisk := hU
    · exact Or.inr (hE ▸ rotated_repB_cmvBshape l R t hparam hRpos)
  · rintro (hE | hshape)
    · refine ⟨0, le_rfl, 0, ?_⟩
      have hU : rot 0 '' unitDisk = unitDisk := by
        change rot 0 '' Metric.ball (0 : Plane) 1 = Metric.ball 0 1
        rw [rot_image_ball]
        have hzero : rot 0 (0 : Plane) = 0 := by
          ext i
          fin_cases i <;> simp [rot]
        rw [hzero]
      calc
        E = unitDisk := hE
        _ = rot 0 '' unitDisk := hU.symm
        _ = rot 0 '' repB l 0 := by rw [EB_endpoint]
    · rcases hshape with
        ⟨hopen, hconn, _, hunit, c, R, hR, hLaw, hfront⟩
      obtain ⟨t, ht⟩ := contactLaw_B_center_alignment c l R hparam hLaw
      have hF := rotated_repB_cmvBshape l R t hparam hR
      rcases hF with ⟨hFopen, hFconn, _, hFunit, _, _, _, _, _⟩
      have hzero : rot t (0 : Plane) = 0 := by
        ext i
        fin_cases i <;> simp [rot]
      have hU : rot t '' unitDisk = unitDisk := by
        change rot t '' Metric.ball (0 : Plane) 1 = Metric.ball 0 1
        rw [rot_image_ball, hzero]
      have hImage : rot t '' repB l R =
          Metric.ball (0 : Plane) 1 ∪
            Metric.ball (rot t (centerB l R)) R := by
        rw [repB, image_union, hU, rot_image_ball]
        rfl
      have hFfront : frontier (rot t '' repB l R) =
          (Metric.sphere 0 1 \ Metric.ball (rot t (centerB l R)) R) ∪
            (Metric.sphere (rot t (centerB l R)) R \ unitDisk) := by
        rw [hImage, frontier_union_of_isOpen Metric.isOpen_ball Metric.isOpen_ball,
          frontier_ball 0 (by norm_num : (1 : ℝ) ≠ 0),
          frontier_ball (rot t (centerB l R)) hR.ne']
        simp [unitDisk]
      have hfrontEq :
          frontier E = frontier (rot t '' repB l R) := by
        rw [hfront, hFfront, ht]
      have hzero : (0 : Plane) ∈ unitDisk := by simp [unitDisk]
      have hmeet : (E ∩ rot t '' repB l R).Nonempty :=
        ⟨0, hunit hzero, hFunit hzero⟩
      have hEq : E = rot t '' repB l R :=
        connected_open_eq_of_same_frontier hopen hFopen hconn hFconn hfrontEq hmeet
      exact ⟨R, le_of_lt hR, t, hEq⟩

#print axioms unit_circle_angle
#print axioms rotate_positive_axis
#print axioms rot_inner
#print axioms rot_sub
#print axioms rot_contacts_image
#print axioms rot_contactLaw
#print axioms connected_open_eq_of_same_frontier
#print axioms frontier_union_of_isOpen
#print axioms frontier_repB
#print axioms repB_isConnected
#print axioms rot_image_ball
#print axioms C_contact_law
#print axioms representativeC_iff
#print axioms rotated_repB_cmvBshape
#print axioms representativeB_iff

#print axioms contact_point_center_distance
#print axioms contactLaw_center_distance
#print axioms contactLaw_B_center_norm_sqrt
#print axioms contactLaw_B_center_alignment
#print axioms contactLaw_zero_center_distance
#print axioms contactLaw_zero_center_norm_sqrt
#check BallDensity.ContractCheck.targetC066
#check BallDensity.ContractCheck.targetC067

end BallDensity

end
