import Finish.BGeom.BunitArc_sweep

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000



/-- Exact signed sweep and frontier characterization required by C099. -/
theorem C099 : ContractCheck.targetC099 := by
  intro l R hl hR
  exact ⟨BunitArc_sweep l R hl hR, BouterArc_sweep l R hl hR,
    BinnerArc_sweep l R hl hR, C099_frontier l R hR⟩

#print axioms C099
#print axioms unit_circle_open_cut_scalar
#print axioms BunitArc_sweep
#print axioms BouterArc_sweep
#print axioms BinnerArc_sweep
#print axioms signed_circle_cut_sweep

end BallDensity.Finish

end
