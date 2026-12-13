import BallDensity.Segment.sweepPoint_norm

noncomputable section
namespace BallDensity
open Set Real
open scoped Topology ENNReal
end BallDensity
noncomputable section
open Set Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace BallDensity


-- C075
 theorem circularSegment_sweep : ∀ (ρ t : ℝ), 0 < ρ → t ∈ Set.Icc 0 Real.pi →
    segmentSweep ρ t = Metric.sphere (0 : SegmentPlane) ρ ∩ circularSegment ρ t := by
  intro ρ t hρ ht
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hθabs : |θ| ≤ t := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcos : Real.cos t ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) ht.2 hθabs
    have hnorm : ‖sweepPoint ρ θ‖ = ρ := sweepPoint_norm ρ θ hρ
    constructor
    · simpa [Metric.mem_sphere, dist_zero_right, sweepPoint] using hnorm
    · constructor
      · simpa [Metric.mem_closedBall, dist_zero_right, sweepPoint] using hnorm.le
      · change ρ * Real.cos t ≤ (sweepPoint ρ θ) 0
        simp [sweepPoint]
        exact mul_le_mul_of_nonneg_left hcos (le_of_lt hρ)
  · intro hx
    rcases hx with ⟨hSphere, hCap⟩
    rcases hCap with ⟨_, hCut⟩
    change ρ * Real.cos t ≤ x 0 at hCut
    have hnormx : ‖x‖ = ρ := by
      simpa [Metric.mem_sphere, dist_zero_right] using hSphere
    let z : ℂ := (x 0 : ℂ) + (x 1) * Complex.I
    have hre : z.re = x 0 := by simp [z]
    have him : z.im = x 1 := by simp [z]
    have hcoord : (x 0) ^ 2 + (x 1) ^ 2 = ρ ^ 2 := by
      have h := congrArg (fun r : ℝ => r ^ 2) hnormx
      rw [EuclideanSpace.norm_sq_eq] at h
      simpa [Fin.sum_univ_succ] using h
    have hnormz : ‖z‖ = ρ := by
      have hzsq : ‖z‖ ^ 2 = ρ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        nlinarith [hcoord]
      nlinarith [norm_nonneg z, hρ]
    let θ : ℝ := z.arg
    have hθarg : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
      simpa [θ] using Complex.arg_mem_Ioc z
    have hθabsπ : |θ| ≤ Real.pi := by
      apply abs_le.mpr
      constructor <;> simp only [Set.mem_Ioc] at hθarg <;> linarith
    have hcos : Real.cos t ≤ Real.cos |θ| := by
      have hcut' : ρ * Real.cos t ≤ ρ * Real.cos θ := by
        calc
          ρ * Real.cos t ≤ x 0 := hCut
          _ = z.re := hre.symm
          _ = ‖z‖ * Real.cos θ := (Complex.norm_mul_cos_arg z).symm
          _ = ρ * Real.cos θ := by rw [hnormz]
      have hcosθ : Real.cos t ≤ Real.cos θ := by
        have hdiv := div_le_div_of_nonneg_right hcut' (le_of_lt hρ)
        field_simp [hρ.ne'] at hdiv
        exact hdiv
      simpa [Real.cos_abs] using hcosθ
    have hθle : |θ| ≤ t := by
      have h := Real.arccos_le_arccos hcos
      rw [Real.arccos_cos (abs_nonneg θ) hθabsπ,
        Real.arccos_cos ht.1 ht.2] at h
      exact h
    have hθmem : θ ∈ Set.Icc (-t) t := by
      rcases abs_le.mp hθle with ⟨hlo, hhi⟩
      exact ⟨hlo, hhi⟩
    refine ⟨θ, hθmem, ?_⟩
    change sweepPoint ρ θ = x
    ext i
    fin_cases i
    · change ρ * Real.cos θ = x 0
      calc
        ρ * Real.cos θ = ‖z‖ * Real.cos θ := by rw [hnormz]
        _ = z.re := Complex.norm_mul_cos_arg z
        _ = x 0 := hre
    · change ρ * Real.sin θ = x 1
      calc
        ρ * Real.sin θ = ‖z‖ * Real.sin θ := by rw [hnormz]
        _ = z.im := Complex.norm_mul_sin_arg z
        _ = x 1 := him

end BallDensity


noncomputable section

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

namespace BallDensity

end BallDensity
end
end
end
