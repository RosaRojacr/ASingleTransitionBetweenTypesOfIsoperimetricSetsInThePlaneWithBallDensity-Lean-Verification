import Mathlib
import BallDensity.ContractCheck
import Next.CCuts.C_tip_angle

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000

/-- On a unit circle, a signed sweep is exactly the cosine-threshold arc.
The inverse angle is `arccos x`, with its sign selected by the second coordinate. -/
theorem CHalf_signedTrigArc_iff (t x y : ℝ)
    (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) (hcircle : x ^ 2 + y ^ 2 = 1) :
    (∃ θ : ℝ, θ ∈ Set.Icc (-t) t ∧
      Real.cos θ = x ∧ Real.sin θ = y) ↔ Real.cos t ≤ x := by
  constructor
  · rintro ⟨θ, hθ, hcos, _⟩
    calc
      Real.cos t ≤ Real.cos θ := cos_ge_of_mem_signed_interval ht0 htπ hθ
      _ = x := hcos
  · intro hthreshold
    have hxlo : -1 ≤ x := by nlinarith [sq_nonneg y, hcircle]
    have hxhi : x ≤ 1 := by nlinarith [sq_nonneg y, hcircle]
    let a : ℝ := Real.arccos x
    have ha0 : 0 ≤ a := Real.arccos_nonneg x
    have haπ : a ≤ Real.pi := Real.arccos_le_pi x
    have hcos : Real.cos a = x := by
      dsimp [a]
      exact Real.cos_arccos hxlo hxhi
    have hrad : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_nonneg y, hcircle]
    have hsq : (Real.sqrt (1 - x ^ 2)) ^ 2 = |y| ^ 2 := by
      rw [Real.sq_sqrt hrad, sq_abs]
      nlinarith [hcircle]
    have hsin : Real.sin a = |y| := by
      dsimp [a]
      rw [Real.sin_arccos]
      nlinarith [Real.sqrt_nonneg (1 - x ^ 2), abs_nonneg y, hsq]
    have hale : a ≤ t := by
      by_contra hnot
      have hta : t < a := lt_of_not_ge hnot
      have hanti := Real.strictAntiOn_cos
        (show t ∈ Set.Icc 0 Real.pi from ⟨ht0, htπ⟩)
        (show a ∈ Set.Icc 0 Real.pi from ⟨ha0, haπ⟩) hta
      rw [hcos] at hanti
      exact (not_lt_of_ge hthreshold) hanti
    let θ : ℝ := if y < 0 then -a else a
    have hθ : θ ∈ Set.Icc (-t) t := by
      dsimp [θ]
      split_ifs <;> constructor <;> linarith [ha0, hale, ht0]
    refine ⟨θ, hθ, ?_, ?_⟩
    · dsimp [θ]
      split_ifs <;> simp [Real.cos_neg, hcos]
    · dsimp [θ]
      split_ifs with hy
      · rw [Real.sin_neg, hsin, abs_of_neg hy]
        ring
      · rw [hsin, abs_of_nonneg (le_of_not_gt hy)]

end BallDensity
end
