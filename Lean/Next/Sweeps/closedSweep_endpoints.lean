import Next.Sweeps.mem_closedSweep_of_mem_Icc

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The two endpoints of a nonnegative closed sweep are present (including tangencies). -/
theorem closedSweep_endpoints (c : Plane) (r ε t : ℝ) (ht : 0 ≤ t) :
    circlePoint c r ε (-t) ∈ closedSweep c r ε t ∧
      circlePoint c r ε t ∈ closedSweep c r ε t := by
  constructor
  · exact mem_closedSweep_of_mem_Icc c r ε t (-t) ⟨le_rfl, by linarith⟩
  · exact mem_closedSweep_of_mem_Icc c r ε t t ⟨by linarith, le_rfl⟩

end BallDensity
end
