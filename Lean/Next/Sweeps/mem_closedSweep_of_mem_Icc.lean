import Mathlib
import BallDensity.ContractCheck

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

/-- Every parameter in the interval of a closed sweep produces a point of that sweep. -/
theorem mem_closedSweep_of_mem_Icc (c : Plane) (r ε t θ : ℝ)
    (hθ : θ ∈ Set.Icc (-t) t) : circlePoint c r ε θ ∈ closedSweep c r ε t := by
  exact ⟨θ, hθ, rfl⟩

end BallDensity
end
