import Mathlib
import BallDensity.ContractCheck

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

-- Joint regularity of the defining area equations, ready for the implicit
-- function theorem.  The second coordinate is the radius variable.
theorem area_equation_joint_smooth :
    ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => areaB w.1.1 w.2 - w.1.2)
      {w | Upos (w.1.1, w.1.2) ∧ 0 < w.2} ∧
    ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => areaC w.1.1 w.2 - w.1.2)
      {w | Upos (w.1.1, w.1.2) ∧ 0 < w.2} := by
  constructor
  · have h := ContractCheck.C213 areaB (by simp)
    have hf : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) := by fun_prop
    have hm : MapsTo (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2))
        {w | Upos (w.1.1, w.1.2) ∧ 0 < w.2} {z | Upos z} := by
      intro w hw
      exact ⟨hw.1.1, hw.2⟩
    have hcomp := h.comp hf.contDiffOn hm
    have hp : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => w.1.2) := by fun_prop
    convert hcomp.sub hp.contDiffOn using 1 <;> ext w <;> rfl
  · have h := ContractCheck.C213 areaC (by simp)
    have hf : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) := by fun_prop
    have hm : MapsTo (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2))
        {w | Upos (w.1.1, w.1.2) ∧ 0 < w.2} {z | Upos z} := by
      intro w hw
      exact ⟨hw.1.1, hw.2⟩
    have hcomp := h.comp hf.contDiffOn hm
    have hp : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => w.1.2) := by fun_prop
    convert hcomp.sub hp.contDiffOn using 1 <;> ext w <;> rfl

end BallDensity
end
