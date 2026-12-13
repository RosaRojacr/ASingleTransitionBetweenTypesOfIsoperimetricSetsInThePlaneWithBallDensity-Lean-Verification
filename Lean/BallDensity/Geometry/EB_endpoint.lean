import Mathlib

noncomputable section

namespace BallDensity

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C015
abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- C016
 def e1 : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
-- Emit the rewrite theorem once here, not in each independent importer.
#print equations e1

-- C017
 def unitDisk : Set Plane := Metric.ball 0 1

-- C018
 def centerB (l R : ℝ) : Plane := Real.sqrt (R ^ 2 + 1 - 2 * l * R) • e1

-- C019
 def centerC (R : ℝ) : Plane := Real.sqrt (1 + R ^ 2) • e1

-- C020
 def repB (l R : ℝ) : Set Plane := unitDisk ∪ Metric.ball (centerB l R) R

-- C054
 theorem EB_endpoint : ∀ l : ℝ, repB l 0 = unitDisk := by
  intro l
  ext x
  simp [repB, unitDisk, centerB, Real.sqrt_one, Metric.ball]

end BallDensity
end
