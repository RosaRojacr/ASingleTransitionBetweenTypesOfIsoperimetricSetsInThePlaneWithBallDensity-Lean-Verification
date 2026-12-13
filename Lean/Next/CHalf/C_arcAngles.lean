import Next.CHalf.CHalf_zeroSine_cases

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The exact C100 target, assembled from its three new set equalities and
the imported, already-verified tip-angle and frontier lemmas. -/
theorem C_arcAngles : ContractCheck.targetC100 := by
  intro R hR
  exact ⟨CHalf_CinnerArc_eq R hR, CHalf_CouterArc_eq R hR,
    CHalf_ClensUnitArc_eq R hR, C_tip_angle R hR,
    frontier_repC_eq_arcs R hR⟩

#print axioms BallDensity.CHalf_zeroSine_cases
#print axioms BallDensity.C_arcAngles
#print axioms BallDensity.CHalf_CouterArc_eq
#print axioms BallDensity.CHalf_CinnerArc_eq
#print axioms BallDensity.CHalf_ClensUnitArc_eq
#print axioms BallDensity.CHalf_signedTrigArc_iff
#check BallDensity.ContractCheck.targetC100

end BallDensity
end
