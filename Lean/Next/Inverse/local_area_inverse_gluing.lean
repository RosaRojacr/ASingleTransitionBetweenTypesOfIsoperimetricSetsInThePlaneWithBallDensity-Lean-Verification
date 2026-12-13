import Next.Inverse.areaC_local_inverse

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem local_area_inverse_gluing : ContractCheck.targetC217 := by
  change
    (∀ z : ℝ × ℝ, U z →
      ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g z ∧
        ∀ᶠ w in 𝓝 z, U w ∧ 0 < g w ∧ areaB w.1 (g w) = w.2 ∧
          g w = RB w.1 w.2) ∧
    (∀ z : ℝ × ℝ, Upos z →
      ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g z ∧
        ∀ᶠ w in 𝓝 z, Upos w ∧ 0 < g w ∧ areaC w.1 (g w) = w.2 ∧
          g w = RC w.1 w.2)
  constructor
  · intro z hz
    have hspec := (ContractCheck.C157 z.1 hz.1).1 z.2 hz.2.le
    have hR : 0 < RB z.1 z.2 :=
      (ContractCheck.C157 z.1 hz.1).2.2.2.2.1 z.2 hz.2
    exact areaB_local_inverse z hz (RB z.1 z.2) hR hspec.2
  · intro z hz
    have hspec := (ContractCheck.C157 z.1 hz.1).2.1 z.2 hz.2.le
    have hR : 0 < RC z.1 z.2 :=
      (ContractCheck.C157 z.1 hz.1).2.2.2.2.2 z.2 hz.2
    exact areaC_local_inverse z hz (RC z.1 z.2) hR hspec.2

end BallDensity
end
