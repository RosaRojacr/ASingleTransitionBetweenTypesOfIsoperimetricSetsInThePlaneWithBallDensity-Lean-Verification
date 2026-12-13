import Next.BCuts.Btip_mem_B_arcs

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000

  
/-- The sine coordinate of a signed endpoint uses the supplementary angle. -/
theorem Bsin_pi_sub (t : ℝ) : Real.sin (Real.pi - t) = Real.sin t := by
  exact Real.sin_pi_sub t


#print axioms BallDensity.Btip_mem_B_arcs
#print axioms BallDensity.Bsin_pi_sub
#check BallDensity.ContractCheck.targetC099

end BallDensity

end
