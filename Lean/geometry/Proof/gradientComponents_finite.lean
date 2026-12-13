import Mathlib
import BallDensity.Geometry.finite_weighted_mass_iff

noncomputable section

namespace BallDensity

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C036
 theorem gradientComponents_finite : ∀ (E : Set Plane) (μ : PlaneGradient), RepresentsGradient E μ → ∀ i : Fin 2, (gradComponent μ i).totalVariation Set.univ < ⊤ ∧ ∀ K : Set Plane, IsCompact K → (gradComponent μ i).totalVariation K < ⊤ := by
  intro E μ hμ i
  constructor
  · exact measure_lt_top _ _
  · intro K hK
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ K)) (measure_lt_top _ _)

end BallDensity

end
