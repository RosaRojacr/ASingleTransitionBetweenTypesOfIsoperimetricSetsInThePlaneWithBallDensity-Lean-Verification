import Finish.ArcLengths.C116

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval
set_option maxHeartbeats 2000000


/-- Exact C117 C-arc lengths from the carried exact C100 arc identities. -/
theorem C117 : ContractCheck.targetC117 := by
  intro R hR
  have hC100 := C_arcAngles R hR
  rcases hC100 with ⟨hinner, houter, _, _, _⟩
  have hangleRange : angleC R ∈ Set.Ioo 0 (Real.pi / 2) :=
    (angleC_inverse.2.2.1 R hR).1
  have hinner0 : 0 ≤ angleC R := hangleRange.1.le
  have hinnerπ : angleC R ≤ Real.pi := by
    linarith [hangleRange.2, Real.pi_pos]
  have houter0 : 0 ≤ Real.pi - angleC R := by
    linarith [hangleRange.2, Real.pi_pos]
  have houterπ : Real.pi - angleC R ≤ Real.pi := by
    linarith [hangleRange.1]
  constructor
  · rw [hinner]
    exact closedSweep_h1_exact_le_pi (centerC R) R (-1) (angleC R)
      hR (by norm_num) hinner0 hinnerπ
  · rw [houter]
    exact closedSweep_h1_exact_le_pi (centerC R) R 1 (Real.pi - angleC R)
      hR (by norm_num) houter0 houterπ

#print ContractCheck.targetC116
#print ContractCheck.targetC117
#print axioms C116
#print axioms C117
#check C116
#check C117

end BallDensity.Finish

end
