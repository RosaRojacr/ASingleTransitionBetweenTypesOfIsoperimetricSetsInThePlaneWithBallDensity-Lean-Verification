import Next.Sweeps.closedSweep_endpoints

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- Both C-family tips are genuine points of the two-circle intersection. -/
theorem Ctip_mem_contacts (R : ℝ) (hR : 0 < R) :
    Ctip R 1 ∈ contacts (centerC R) R ∧
      Ctip R (-1) ∈ contacts (centerC R) R := by
  have h := (C_orthogonal R hR).2.2.2.2.1
  change Ctip R 1 ∈ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerC R) R ∧
    Ctip R (-1) ∈ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerC R) R
  rw [h]
  constructor <;> simp

end BallDensity
end
