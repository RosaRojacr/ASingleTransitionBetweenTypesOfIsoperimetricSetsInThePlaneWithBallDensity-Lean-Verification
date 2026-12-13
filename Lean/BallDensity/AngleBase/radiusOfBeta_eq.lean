import Mathlib
import BallDensity.Data.discriminant_positive
import BallDensity.Geometry.finite_weighted_mass_iff

noncomputable section

namespace BallDensity

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C102
 def radiusOfBeta (l t : ℝ) : ℝ := l + sineA l * (Real.cos t / Real.sin t)

-- C103
 def radiusOfCangle (t : ℝ) : ℝ := Real.cos t / Real.sin t

-- C104
 theorem radiusOfBeta_eq : ∀ (l t : ℝ), densityParam l → t ∈ Set.Ioc 0 (Real.pi - angleA l) → 0 < Real.sin t ∧ radiusOfBeta l t = Real.sin (t + angleA l) / Real.sin t := by
  intro l t hl ht
  have ha := angle_constants l hl
  rcases ha with ⟨ha0, ha_lt, hcos, hsin, hs0, hs1⟩
  have ht0 : 0 < t := ht.1
  have htpi : t < Real.pi := lt_of_le_of_lt ht.2 (by linarith)
  have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  refine ⟨hst, ?_⟩
  unfold radiusOfBeta
  rw [Real.sin_add, hsin, hcos]
  field_simp
  <;> ring

end BallDensity
end
