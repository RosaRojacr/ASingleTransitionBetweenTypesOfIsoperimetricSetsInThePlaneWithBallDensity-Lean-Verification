import Next.Sweeps.C_sweep_halfAngle

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The two contact tips are the two endpoints of the prescribed unit sweep. -/
theorem Ctip_mem_unitSweep (R : ℝ) (hR : 0 < R) :
    Ctip R 1 ∈ closedSweep 0 1 1 (Real.pi / 2 - angleC R) ∧
      Ctip R (-1) ∈ closedSweep 0 1 1 (Real.pi / 2 - angleC R) := by
  have ht : 0 ≤ Real.arctan R := (Real.arctan_pos.mpr hR).le
  obtain ⟨hlo, hhi⟩ := closedSweep_endpoints (0 : Plane) 1 1 (Real.arctan R) ht
  rw [C_sweep_halfAngle]
  rcases Ctip_circlePoint R with ⟨hp, hq⟩
  rw [← hp] at hhi
  rw [← hq] at hlo
  exact ⟨hhi, hlo⟩

end BallDensity

 #print axioms BallDensity.Ctip_mem_contacts
 #print axioms BallDensity.mem_closedSweep_of_mem_Icc
 #print axioms BallDensity.closedSweep_endpoints
#check BallDensity.ContractCheck.targetC099
#check BallDensity.ContractCheck.targetC100

end
