import BallDensity.Segment.circularSegment_slice

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal
end BallDensity
noncomputable section
open Set Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity
end BallDensity
noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity
end BallDensity
noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity


theorem circularSegment_area_interval (ρ t : ℝ) (hρ : 0 < ρ)
    (ht : t ∈ Set.Icc 0 Real.pi) :
    (∫ u in (ρ * Real.cos t)..ρ, 2 * Real.sqrt (ρ ^ 2 - u ^ 2)) = ρ ^ 2 * seg t := by
  let f : ℝ → ℝ := fun θ => ρ * Real.cos θ
  let f' : ℝ → ℝ := fun θ => -ρ * Real.sin θ
  let g : ℝ → ℝ := fun u => 2 * Real.sqrt (ρ ^ 2 - u ^ 2)
  have hderiv (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) t) :
      HasDerivAt f (f' θ) θ := by
    dsimp [f, f']
    convert (Real.hasDerivAt_cos θ).const_mul ρ using 1 <;> ring
  have hf' : ContinuousOn f' (Set.uIcc (0 : ℝ) t) := by
    dsimp [f']
    fun_prop
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hsub : (∫ θ in (0 : ℝ)..t, (g ∘ f) θ * f' θ) =
      ∫ u in ρ..(ρ * Real.cos t), g u := by
    simpa [f] using (intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := t) (f := f) (f' := f') (g := g) hderiv hf' hg)
  have hsqrt (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) t) :
      Real.sqrt (ρ ^ 2 - (ρ * Real.cos θ) ^ 2) = ρ * Real.sin θ := by
    have hθ' : θ ∈ Set.Icc (0 : ℝ) Real.pi := by
      rw [Set.uIcc_of_le ht.1] at hθ
      exact ⟨hθ.1, hθ.2.trans ht.2⟩
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ'
    have hrad : ρ ^ 2 - (ρ * Real.cos θ) ^ 2 = (ρ * Real.sin θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hrad, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg hρ.le hsin)]
  have hnegative :
      (∫ θ in (0 : ℝ)..t, (g ∘ f) θ * f' θ) =
        -(∫ θ in (0 : ℝ)..t, 2 * ρ ^ 2 * Real.sin θ ^ 2) := by
    calc
      _ = ∫ θ in (0 : ℝ)..t, -(2 * ρ ^ 2 * Real.sin θ ^ 2) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        dsimp [g, f, f']
        rw [hsqrt θ hθ]
        ring
      _ = -(∫ θ in (0 : ℝ)..t, 2 * ρ ^ 2 * Real.sin θ ^ 2) :=
        intervalIntegral.integral_neg
  have hFTC : (∫ θ in (0 : ℝ)..t, 2 * Real.sin θ ^ 2) = seg t := by
    simpa [seg_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := t)
        (fun x _ => seg_deriv x)
        ((by fun_prop : Continuous (fun x : ℝ => 2 * Real.sin x ^ 2)).intervalIntegrable 0 t))
  have hscaled :
      (∫ θ in (0 : ℝ)..t, 2 * ρ ^ 2 * Real.sin θ ^ 2) = ρ ^ 2 * seg t := by
    calc
      _ = ∫ θ in (0 : ℝ)..t, ρ ^ 2 * (2 * Real.sin θ ^ 2) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        ring
      _ = ρ ^ 2 * ∫ θ in (0 : ℝ)..t, 2 * Real.sin θ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      _ = ρ ^ 2 * seg t := by rw [hFTC]
  calc
    _ = -(∫ u in ρ..(ρ * Real.cos t), g u) := by
      rw [intervalIntegral.integral_symm]
    _ = -(∫ θ in (0 : ℝ)..t, (g ∘ f) θ * f' θ) := by rw [hsub]
    _ = ∫ θ in (0 : ℝ)..t, 2 * ρ ^ 2 * Real.sin θ ^ 2 := by
      rw [hnegative]
      simp
    _ = ρ ^ 2 * seg t := hscaled

end BallDensity
end
end
end
end
