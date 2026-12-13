import Mathlib
import BallDensity.Common.G_deriv_uniform

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C194
def pZero (l : ℝ) : ℝ := sInf {p : ℝ | p0 l < p ∧ commonAreaDiff l p = 0}

-- C195
def transitionArea (l : ℝ) : ℝ := areaB l (rB l (pZero l))

-- C196
def transitionPerim (l : ℝ) : ℝ := profileB l (transitionArea l)

theorem crossing_data (l : ℝ) (hl : densityParam l) :
    (∀ p > p0 l, commonAreaDiff l p < commonAreaDiff l (p0 l) - (l*(angleA l-sineA l)/Real.pi)*(p-p0 l)) ∧
    StrictAntiOn (commonAreaDiff l) (Ici (p0 l)) ∧ ∃! p, p0 l < p ∧ commonAreaDiff l p = 0 := by
  apply unique_zero_of_slope _ _ _ (div_pos (angle_gap_pos l hl).2.2 Real.pi_pos)
    (G_lower_pos l hl) (G_continuous l hl)
  intro p hp
  exact ⟨_, (commonAreaDiff_deriv l p hl hp).1.differentiableAt.hasDerivAt, (G_deriv_uniform l p hl hp).1⟩

end BallDensity
end
