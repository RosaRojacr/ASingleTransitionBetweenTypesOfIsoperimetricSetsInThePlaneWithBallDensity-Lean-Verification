import Mathlib
import joint.Proof.joint_sineA_contDiffAt

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C213
theorem analytic_joint_smooth : ∀ f ∈ ([areaB, perimB, areaC, perimC, beta, alpha, fun l _ => angleA l, fun l _ => sineA l] : List (ℝ → ℝ → ℝ)), ContDiffOn ℝ ∞ (Function.uncurry f) {z | Upos z} := by
  intro f hf z hz
  have ha := joint_angleA_contDiffAt z.1 z.2 hz.1
  have hs := joint_sineA_contDiffAt z.1 z.2 hz.1
  have hne := (angle_constants z.1 hz.1).2.2.2.2.1.ne'
  have hb : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => beta w.1 w.2) z := by
    unfold beta
    exact contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z
      ((contDiffAt_snd.sub contDiffAt_fst).div hs hne))
  have hc : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => angleC w.2) z :=
    contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z contDiffAt_snd)
  have hd : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => alpha w.1 w.2) z := hb.add ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  apply ContDiffAt.contDiffWithinAt
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => areaB w.1 w.2) z
    unfold areaB seg; fun_prop
  · change ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => perimB w.1 w.2) z
    unfold perimB; fun_prop
  · change ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => areaC w.1 w.2) z
    unfold areaC seg; fun_prop
  · change ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => perimC w.1 w.2) z
    unfold perimC; fun_prop
  · exact hb
  · exact hd
  · exact ha
  · exact hs

end BallDensity

end
