import Paper.Profiles.singletonValues

namespace BallDensity.Paper
open Set


theorem realizes : ArcGeometry → ContractCheck.targetC159 := by
  intro hG l hl
  obtain ⟨hB, hC⟩ := singletonValues hG l hl
  constructor
  · intro v hv
    rw [profileB, hB v hv, csInf_singleton]
  · intro v hv
    rw [profileC, hC v hv, csInf_singleton]

#print axioms familyValuesB
#print axioms familyValuesC
#print axioms singletonValues
#print axioms realizes

end BallDensity.Paper
