import Mathlib
import BallDensity.Monotone.radius_strictMono

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology

-- C109
theorem angular_endpoints : ∀ l : ℝ, densityParam l → Tendsto (beta l) atTop (𝓝 0) ∧ repB l 0 = unitDisk ∧ (∀ R : ℝ, 0 ≤ R → (beta l R = Real.pi - angleA l ↔ R = 0)) ∧ Tendsto angleC atTop (𝓝 0) ∧ Tendsto angleC (𝓝[>] 0) (𝓝 (Real.pi / 2)) ∧ Tendsto radiusOfCangle (𝓝[>] 0) atTop ∧ Tendsto radiusOfCangle (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
  intro l hl
  have hc : Tendsto angleC atTop (𝓝 0) := by
    unfold angleC
    simpa using (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_sub (Real.pi / 2)
  have hs := (angle_constants l hl).2.2.2.2.1
  have h : Tendsto (fun x : ℝ => (x - l) / sineA l) atTop atTop := by
    simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-l) tendsto_id).atTop_div_const hs
  refine ⟨hc.comp h, EB_endpoint l, ?_, hc, ?_, ?_, ?_⟩
  · intro R hR
    rw [← (beta_inverse l hl).1]
    constructor
    · intro he
      simpa [(beta_inverse l hl).2.1 R hR |>.2.2.2.2, (beta_inverse l hl).2.1 0 le_rfl |>.2.2.2.2] using
        congrArg (radiusOfBeta l) he
    · exact fun e => congrArg _ e
  · have ht : Continuous angleC := by unfold angleC; fun_prop
    simpa [angleC] using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · apply tendsto_atTop.2
    intro b
    have hp : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have ht := (angleC_inverse.2.2.1 _ hp).1
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht.1).filter_mono nhdsWithin_le_nhds] with t h₀ h
    have hy := angleC_inverse.1 (show t ∈ Ioo 0 (Real.pi / 2) from ⟨h₀, h.trans ht.2⟩) ht h
    rw [(angleC_inverse.2.2.1 _ hp).2.2.2] at hy
    exact (le_max_left _ _).trans hy.le
  · have hd : ContinuousAt radiusOfCangle (Real.pi / 2) :=
      Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt (by simp)
    simpa [radiusOfCangle] using hd.continuousWithinAt (s := Iio (Real.pi / 2)) |>.tendsto

end BallDensity
end
