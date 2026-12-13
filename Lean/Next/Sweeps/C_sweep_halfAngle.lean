import Next.Sweeps.Ctip_circlePoint

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The C half-sweep angle is on the principal acute arctangent branch. -/
theorem C_sweep_halfAngle (R : ℝ) :
    Real.pi / 2 - angleC R = Real.arctan R := by
  unfold angleC
  ring

end BallDensity
end
