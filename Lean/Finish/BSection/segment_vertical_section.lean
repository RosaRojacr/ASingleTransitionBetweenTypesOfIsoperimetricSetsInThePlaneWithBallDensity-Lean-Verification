import Mathlib
import BallDensity.ContractCheck
import Finish.BArcChord.C099_frontier
import Next.BHalf.BHalf_Bcircle_cut
import Next.BCuts.Bsin_pi_sub
import Finish.BGeom.C099

noncomputable section
namespace BallDensity.Finish

open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace

set_option maxHeartbeats 2000000

/-- A vertical segment with endpoints at heights `-h` and `h` is the part
of that vertical line satisfying the squared-height bound. -/
theorem segment_vertical_section (pminus pplus : Plane) (q h : ℝ)
    (hh : 0 < h)
    (hm0 : pminus 0 = q) (hp0 : pplus 0 = q)
    (hm1 : pminus 1 = -h) (hp1 : pplus 1 = h) :
    segment ℝ pminus pplus = {x : Plane | x 0 = q ∧ x 1 ^ 2 ≤ h ^ 2} := by
  have hline0 (t : ℝ) :
      ((1 - t) • pminus + t • pplus) 0 = q := by
    simp [hm0, hp0]
    ring
  have hline1 (t : ℝ) :
      ((1 - t) • pminus + t • pplus) 1 = (2 * t - 1) * h := by
    simp [hm1, hp1]
    ring
  rw [segment_eq_image]
  ext x
  rw [Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · exact hline0 t
    · have htlo := ht.1
      have hthi := ht.2
      have hlo : -1 ≤ 2 * t - 1 := by linarith
      have hhi : 2 * t - 1 ≤ 1 := by linarith
      have hlo' := mul_le_mul_of_nonneg_right hlo hh.le
      have hhi' := mul_le_mul_of_nonneg_right hhi hh.le
      rw [hline1]
      nlinarith [hlo', hhi']
  · rintro ⟨hx0, hx1⟩
    have hxlo : -h ≤ x 1 := by nlinarith [hx1, hh]
    have hxhi : x 1 ≤ h := by nlinarith [hx1, hh]
    let t : ℝ := (x 1 + h) / (2 * h)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [t]
      constructor
      · apply div_nonneg
        · linarith
        · positivity
      · apply (div_le_iff₀ (by positivity : 0 < 2 * h)).2
        linarith
    have hpoint : (1 - t) • pminus + t • pplus = x := by
      ext i
      fin_cases i
      · change ((1 - t) • pminus + t • pplus) 0 = x 0
        rw [hline0, hx0]
      · change ((1 - t) • pminus + t • pplus) 1 = x 1
        rw [hline1]
        dsimp [t]
        field_simp [hh.ne']
        <;> ring
    exact ⟨t, ht, hpoint⟩

end BallDensity.Finish
end
