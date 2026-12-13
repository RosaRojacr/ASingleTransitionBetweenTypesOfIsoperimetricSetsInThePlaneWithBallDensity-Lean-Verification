import Mathlib

noncomputable section

namespace BallDensity

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C001
 def densityParam (l : ℝ) : Prop := 0 < l ∧ l < 1

-- C002
 def angleA (l : ℝ) : ℝ := Real.arccos l

-- C003
 def sineA (l : ℝ) : ℝ := Real.sqrt (1 - l ^ 2)

-- C004
 def seg (t : ℝ) : ℝ := t - Real.sin t * Real.cos t

-- C005
 def discr (l R : ℝ) : ℝ := R ^ 2 - 2 * l * R + 1

-- C006
 def beta (l R : ℝ) : ℝ := Real.pi / 2 - Real.arctan ((R - l) / sineA l)

-- C007
 def alpha (l R : ℝ) : ℝ := beta l R + angleA l

-- C008
 def angleC (R : ℝ) : ℝ := Real.pi / 2 - Real.arctan R
-- Emit the rewrite theorem once here, not in each independent importer.
#print equations angleC

-- C009
 def perimB (l R : ℝ) : ℝ := 2 * ((Real.pi - beta l R) * R + l * alpha l R)

-- C010
 def areaB (l R : ℝ) : ℝ := R ^ 2 * (Real.pi - seg (beta l R)) + seg (alpha l R) - (1 - l) * Real.pi

-- C011
 def perimC (l R : ℝ) : ℝ := 2 * R * (Real.pi - (1 - l) * angleC R)

-- C012
 def areaC (l R : ℝ) : ℝ := R ^ 2 * (Real.pi - (1 - l) * seg (angleC R)) - (1 - l) * seg (Real.pi / 2 - angleC R)

-- C013
 theorem angle_constants : ∀ l : ℝ, densityParam l → 0 < angleA l ∧ angleA l < Real.pi / 2 ∧ Real.cos (angleA l) = l ∧ Real.sin (angleA l) = sineA l ∧ 0 < sineA l ∧ sineA l < 1 := by
  intro l hl
  rcases hl with ⟨hl0, hl1⟩
  unfold angleA sineA
  have hminus : -1 ≤ l := by linarith
  have hupper : l ≤ 1 := le_of_lt hl1
  have hroot : 0 < 1 - l ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hl1) (show 0 < 1 + l by linarith)]
  have hangle_pos : 0 < Real.arccos l := Real.arccos_pos.mpr hl1
  have hangle_lt : Real.arccos l < Real.pi / 2 := by
    have h := Real.arccos_lt_arccos (by norm_num : -1 ≤ (0 : ℝ)) hl0 hupper
    simpa [Real.arccos_zero] using h
  have hcos : Real.cos (Real.arccos l) = l := Real.cos_arccos hminus hupper
  have hsin : Real.sin (Real.arccos l) = Real.sqrt (1 - l ^ 2) := Real.sin_arccos l
  have hspos : 0 < Real.sqrt (1 - l ^ 2) := Real.sqrt_pos.mpr hroot
  have hslt : Real.sqrt (1 - l ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : 0 < (1 : ℝ))]
    nlinarith [sq_pos_of_pos hl0]
  exact ⟨hangle_pos, hangle_lt, hcos, hsin, hspos, hslt⟩

end BallDensity
end
