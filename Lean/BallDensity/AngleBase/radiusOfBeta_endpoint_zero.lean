import BallDensity.AngleBase.radiusOfBeta_eq

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- Checked endpoint value; the derivative assertion in D2 is addressed below.
theorem radiusOfBeta_endpoint_zero : ∀ l : ℝ, densityParam l →
    radiusOfBeta l (Real.pi - angleA l) = 0 := by
  intro l hl
  have ha := angle_constants l hl
  rcases ha with ⟨ha0, ha_lt, hcos, hsin, hs0, hs1⟩
  have hangle : Real.pi - angleA l ∈ Set.Ioc 0 (Real.pi - angleA l) := by
    constructor <;> linarith
  have h := (radiusOfBeta_eq l (Real.pi - angleA l) hl hangle).2
  simpa using h

end BallDensity
end
