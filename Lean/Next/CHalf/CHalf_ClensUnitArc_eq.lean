import Next.CHalf.CHalf_centerC_distSq

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem CHalf_ClensUnitArc_eq (R : ℝ) (hR : 0 < R) :
    ClensUnitArc R =
      closedSweep 0 1 1 (Real.pi / 2 - angleC R) := by
  let t : ℝ := Real.pi / 2 - angleC R
  let d : ℝ := Real.sqrt (1 + R ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdsq : d ^ 2 = 1 + R ^ 2 := by
    dsimp [d]
    exact Real.sq_sqrt (by positivity)
  have ht : t = Real.arctan R := by
    dsimp [t, angleC]
    ring
  have ht0 : 0 ≤ t := by rw [ht]; exact (Real.arctan_pos.mpr hR).le
  have htπ : t ≤ Real.pi := by
    rw [ht]
    nlinarith [Real.arctan_lt_pi_div_two R, Real.pi_pos]
  have hcost : Real.cos t = 1 / d := by
    rw [ht, Real.cos_arctan]
  have hcenter : centerC R = d • e1 := by
    dsimp [centerC, d]
  ext P
  change P ∈ Metric.sphere (0 : Plane) 1 ∩
      Metric.closedBall (centerC R) R ↔
    P ∈ closedSweep 0 1 1 t
  rw [closedSweep, Set.mem_image]
  constructor
  · rintro ⟨hsphere, hball⟩
    have hnorm : ‖P‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hsphere
    have hcircle : (P 0) ^ 2 + (P 1) ^ 2 = 1 := by
      rw [← CHalf_normSq_coords]
      rw [hnorm]
      norm_num
    have hdist : ‖P - centerC R‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    have hdistSq : ‖P - centerC R‖ ^ 2 ≤ R ^ 2 := by
      nlinarith [norm_nonneg (P - centerC R)]
    have hcoordSq : (P 0 - d) ^ 2 + (P 1) ^ 2 ≤ R ^ 2 := by
      simpa [CHalf_centerC_distSq, d] using hdistSq
    have hcoord : 1 / d ≤ P 0 := by
      have hmul : 1 ≤ d * P 0 := by nlinarith [hcoordSq, hcircle, hdsq]
      exact (div_le_iff₀ hd).2 (by nlinarith [hmul])
    have hthreshold : Real.cos t ≤ P 0 := by rw [hcost]; exact hcoord
    obtain ⟨θ, hθ, hcos, hsin⟩ :=
      (CHalf_signedTrigArc_iff t (P 0) (P 1) ht0 htπ hcircle).2 hthreshold
    refine ⟨θ, hθ, ?_⟩
    ext i
    fin_cases i <;> simp [circlePoint, hcos, hsin]
  · rintro ⟨θ, hθ, hP⟩
    have hcoords0 : (circlePoint 0 1 1 θ) 0 = Real.cos θ := by
      simp [circlePoint]
    have hcoords1 : (circlePoint 0 1 1 θ) 1 = Real.sin θ := by
      simp [circlePoint]
    have hP0 : P 0 = Real.cos θ := by
      have hc0 := congrArg (fun z : Plane => z 0) hP
      rw [hcoords0] at hc0
      exact hc0.symm
    have hcircle : (P 0) ^ 2 + (P 1) ^ 2 = 1 := by
      have hsq := Real.sin_sq_add_cos_sq θ
      have hc0 := congrArg (fun z : Plane => z 0) hP
      have hc1 := congrArg (fun z : Plane => z 1) hP
      rw [hcoords0] at hc0
      rw [hcoords1] at hc1
      rw [← hc0, ← hc1]
      nlinarith [hsq]
    have hnormSq : ‖P‖ ^ 2 = 1 := by
      rw [CHalf_normSq_coords]
      exact hcircle
    have hnorm : ‖P‖ = 1 := by
      nlinarith [norm_nonneg P, hnormSq]
    have hcosbound : Real.cos t ≤ Real.cos θ :=
      cos_ge_of_mem_signed_interval ht0 htπ hθ
    have hcenterNormSq : ‖centerC R‖ ^ 2 = 1 + R ^ 2 :=
      (C_orthogonal R hR).1
    have hcenterInner : inner ℝ P (centerC R) = d * P 0 := by
      rw [hcenter, real_inner_smul_right]
      simp [e1, PiLp.inner_apply]
    rw [hP0] at hcenterInner
    have hdistSqFormula :
        ‖P - centerC R‖ ^ 2 =
          ‖P‖ ^ 2 - 2 * inner ℝ P (centerC R) + ‖centerC R‖ ^ 2 :=
      norm_sub_sq_real P (centerC R)
    have hdistSq : ‖P - centerC R‖ ^ 2 ≤ R ^ 2 := by
      rw [hdistSqFormula, hnormSq, hcenterNormSq, hcenterInner]
      have hmul : 1 ≤ d * Real.cos θ := by
        have := mul_le_mul_of_nonneg_left hcosbound hd.le
        simpa [hcost, hd.ne'] using this
      nlinarith [hdsq]
    have hdist : ‖P - centerC R‖ ≤ R := by
      nlinarith [norm_nonneg (P - centerC R), hdistSq]
    constructor
    · simpa [Metric.mem_sphere, dist_zero_right] using hnorm
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hdist

end BallDensity
end
