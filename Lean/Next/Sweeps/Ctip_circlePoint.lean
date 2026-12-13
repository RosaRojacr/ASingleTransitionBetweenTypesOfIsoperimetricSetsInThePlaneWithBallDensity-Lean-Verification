import Next.Sweeps.Ctip_mem_contacts

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-! The C tips are the two endpoints of the unit-circle sweep, with the
    principal acute half-angle `arctan R`. -/
theorem Ctip_circlePoint (R : ℝ) :
    Ctip R 1 = circlePoint 0 1 1 (Real.arctan R) ∧
      Ctip R (-1) = circlePoint 0 1 1 (-Real.arctan R) := by
  constructor
  · ext i
    fin_cases i <;> simp [Ctip, circlePoint, Real.cos_arctan, Real.sin_arctan]
  · ext i
    fin_cases i <;> simp [Ctip, circlePoint, Real.cos_arctan, Real.sin_arctan] <;> ring

end BallDensity
end
