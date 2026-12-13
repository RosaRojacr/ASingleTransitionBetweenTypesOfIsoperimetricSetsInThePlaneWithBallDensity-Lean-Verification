import Paper.Transfer.theoremOne

namespace BallDensity.Paper
open Set Filter
open scoped Topology


theorem corollaryOne : ArcGeometry → ContractCheck.targetC222 := by
  intro hG l u v hl hu huv h
  have hReal : Realizes l := realizes hG l hl
  have hv := hu.trans huv
  have hPositive : 0 < l * Real.pi := mul_pos hl.1 Real.pi_pos
  rw [hReal.2 u (hPositive.trans hu), hReal.1 u hu.le] at h
  rw [hReal.2 v (hPositive.trans hv), hReal.1 v hv.le]
  exact explicitPersistence l u v hl hu huv h

#print axioms theoremOne
#print axioms corollaryOne

end BallDensity.Paper
