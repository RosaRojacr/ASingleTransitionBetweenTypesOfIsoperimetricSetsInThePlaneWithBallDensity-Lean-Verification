import Finish.ArcMetric.circlePoint_short_metric_bounds

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- Conversion of the sharp local metric estimate to the standard
Lipschitz and antilipschitz interfaces on every sufficiently short closed interval. -/
theorem circlePoint_interval_bilipschitz
    (ε r : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hr : 0 < r)
    (c : Plane) (s : ℝ) (hs : s ^ 2 = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧
      ∀ a b : ℝ, a ≤ b → b - a ≤ δ →
        LipschitzOnWith r.toNNReal (circlePoint c r s) (Set.Icc a b) ∧
        AntilipschitzWith
          ((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹)
          (fun x : Set.Icc a b => circlePoint c r s x.1) := by
  obtain ⟨δ, hδ, hδπ, hscale, hmetric⟩ :=
    circlePoint_short_metric_bounds ε r hε0 hε1 hr
  refine ⟨δ, hδ, hδπ, ?_⟩
  intro a b hab hwidth
  constructor
  · intro x hx y hy
    have hparam : dist x y ≤ δ := by
      rw [Real.dist_eq]
      apply (abs_le).2
      constructor <;> rcases hx with ⟨hax, hxb⟩ <;> rcases hy with ⟨hay, hyb⟩ <;>
        linarith [hwidth]
    have hbound := (hmetric c s x y hs hparam).2
    change edist (circlePoint c r s x) (circlePoint c r s y) ≤
      ENNReal.ofNNReal r.toNNReal * edist x y
    calc
      edist (circlePoint c r s x) (circlePoint c r s y) =
          ENNReal.ofReal (dist (circlePoint c r s x) (circlePoint c r s y)) := edist_dist _ _
      _ ≤ ENNReal.ofReal (r * dist x y) := ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal r * ENNReal.ofReal (dist x y) :=
        ENNReal.ofReal_mul' dist_nonneg
      _ = ENNReal.ofNNReal r.toNNReal * edist x y := by
        rw [← ENNReal.ofNNReal_toNNReal r, ← edist_dist]
  · refine (antilipschitzWith_iff_le_mul_dist).2 ?_
    intro x y
    have hparam : dist x.1 y.1 ≤ δ := by
      have hx := x.2
      have hy := y.2
      rw [Real.dist_eq]
      apply (abs_le).2
      constructor <;> rcases hx with ⟨hax, hxb⟩ <;> rcases hy with ⟨hay, hyb⟩ <;>
        linarith [hwidth]
    have hbound := (hmetric c s x.1 y.1 hs hparam).1
    have hκ : 0 < (1 - ε) * r := hscale
    have hinv : dist x.1 y.1 ≤
        dist (circlePoint c r s x.1) (circlePoint c r s y.1) / ((1 - ε) * r) :=
      (le_div_iff₀ hκ).2 (by nlinarith [hbound])
    have hcast : dist x.1 y.1 ≤ ((1 - ε) * r)⁻¹ *
        dist (circlePoint c r s x.1) (circlePoint c r s y.1) := by
      calc
        dist x.1 y.1 ≤
            dist (circlePoint c r s x.1) (circlePoint c r s y.1) / ((1 - ε) * r) := hinv
        _ = ((1 - ε) * r)⁻¹ *
            dist (circlePoint c r s x.1) (circlePoint c r s y.1) := by
          rw [div_eq_mul_inv]
          ring
    have hK : (↑((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹) : ℝ) =
        ((1 - ε) * r)⁻¹ := by simp
    change dist x.1 y.1 ≤
      (↑((⟨(1 - ε) * r, by positivity⟩ : ℝ≥0)⁻¹) : ℝ) *
        dist (circlePoint c r s x.1) (circlePoint c r s y.1)
    rw [hK]
    exact hcast

#print axioms sine_quotient_lower_near_zero
#print axioms circlePoint_short_interval_bounds
#print axioms circlePoint_short_metric_bounds
#print axioms circlePoint_interval_bilipschitz

end BallDensity.Finish

end
