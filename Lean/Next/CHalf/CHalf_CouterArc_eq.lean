import Next.CHalf.CHalf_CinnerArc_eq

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


theorem CHalf_CouterArc_eq (R : ℝ) (hR : 0 < R) :
    CouterArc R =
      closedSweep (centerC R) R 1 (Real.pi - angleC R) := by
  let t : ℝ := Real.pi - angleC R
  let d : ℝ := Real.sqrt (1 + R ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdsq : d ^ 2 = 1 + R ^ 2 := by
    dsimp [d]
    exact Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ t := by
    dsimp [t, angleC]
    nlinarith [Real.arctan_pos.mpr hR, Real.pi_pos]
  have htπ : t ≤ Real.pi := by
    dsimp [t, angleC]
    nlinarith [Real.arctan_lt_pi_div_two R]
  have hcost : Real.cos t = -(R / d) := by
    dsimp [t, angleC]
    rw [Real.cos_pi_sub, Real.cos_pi_div_two_sub, Real.sin_arctan]
  have hcenter : centerC R = d • e1 := by
    dsimp [centerC, d]
  have hcenter0 : (centerC R) 0 = d := by simp [centerC, e1, d]
  have hcenter1 : (centerC R) 1 = 0 := by simp [centerC, e1]
  ext P
  change P ∈ Metric.sphere (centerC R) R \ Metric.ball 0 1 ↔
    P ∈ closedSweep (centerC R) R 1 t
  rw [closedSweep, Set.mem_image]
  constructor
  · rintro ⟨hsphere, hnotball⟩
    have hdist : ‖P - centerC R‖ = R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hsphere
    have hdistSq : ‖P - centerC R‖ ^ 2 = R ^ 2 := by rw [hdist]
    have hcoordSq : (P 0 - d) ^ 2 + (P 1) ^ 2 = R ^ 2 := by
      simpa [CHalf_centerC_distSq, d] using hdistSq
    let px : ℝ := (P 0 - d) / R
    let py : ℝ := P 1 / R
    have hxcoord : P 0 = d + R * px := by
      dsimp [px]
      field_simp
      ring
    have hycoord : P 1 = R * py := by
      dsimp [py]
      field_simp
    have hcircle : px ^ 2 + py ^ 2 = 1 := by
      dsimp [px, py]
      field_simp [hR.ne']
      nlinarith [hcoordSq]
    have hnorm : 1 ≤ ‖P‖ := by
      apply le_of_not_gt
      intro hlt
      apply hnotball
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    have hnormSq : 1 ≤ (P 0) ^ 2 + (P 1) ^ 2 := by
      have hn := (CHalf_normSq_coords P).symm
      nlinarith [hn, hnorm, norm_nonneg P]
    have hmul : -R ≤ d * px := by
      rw [hxcoord, hycoord] at hnormSq
      have hprod : -(R ^ 2) ≤ (d * px) * R := by
        nlinarith [hnormSq, hcircle, hdsq]
      have htemp := (div_le_iff₀ hR).2 hprod
      have hdiv : -(R ^ 2) / R = -R := by field_simp [hR.ne']
      rw [hdiv] at htemp
      exact htemp
    have hthreshold : Real.cos t ≤ px := by
      rw [hcost]
      have hmul' : -R ≤ px * d := by nlinarith [hmul]
      simpa only [neg_div] using (div_le_iff₀ hd).2 hmul'
    obtain ⟨θ, hθ, hcos, hsin⟩ :=
      (CHalf_signedTrigArc_iff t px py ht0 htπ hcircle).2 hthreshold
    have hfirst : (centerC R) 0 + R * Real.cos θ = P 0 := by
      rw [hcenter0, hcos]
      linarith [hxcoord]
    have hsecond : (centerC R) 1 + R * Real.sin θ = P 1 := by
      rw [hcenter1, hsin]
      linarith [hycoord]
    refine ⟨θ, hθ, ?_⟩
    ext i
    fin_cases i <;> simp [circlePoint, hsecond] <;> nlinarith [hfirst]
  · rintro ⟨θ, hθ, hP⟩
    have hfirst : P 0 = d + R * Real.cos θ := by
      have hc := congrArg (fun z : Plane => z 0) hP
      have hc' : d + R * Real.cos θ = P 0 := by
        simpa [circlePoint, hcenter0] using hc
      exact hc'.symm
    have hsecond : P 1 = R * Real.sin θ := by
      have hc := congrArg (fun z : Plane => z 1) hP
      have hc' : R * Real.sin θ = P 1 := by
        simpa [circlePoint, hcenter1] using hc
      exact hc'.symm
    have hsq := Real.sin_sq_add_cos_sq θ
    have hdistSq : ‖P - centerC R‖ ^ 2 = R ^ 2 := by
      rw [CHalf_centerC_distSq, hfirst, hsecond]
      nlinarith [hsq, hdsq]
    have hdist : ‖P - centerC R‖ = R := by
      nlinarith [norm_nonneg (P - centerC R), hdistSq, hR]
    have hcosbound : Real.cos t ≤ Real.cos θ :=
      cos_ge_of_mem_signed_interval ht0 htπ hθ
    have hmul : -R ≤ d * Real.cos θ := by
      calc
        -R = d * Real.cos t := by rw [hcost]; field_simp [hd.ne']
        _ ≤ d * Real.cos θ := mul_le_mul_of_nonneg_left hcosbound hd.le
    have hnormSq : 1 ≤ (P 0) ^ 2 + (P 1) ^ 2 := by
      rw [hfirst, hsecond]
      nlinarith [hsq, hdsq, hmul]
    have hnorm : 1 ≤ ‖P‖ := by
      have hn := CHalf_normSq_coords P
      nlinarith [hn, hnormSq, norm_nonneg P]
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_sphere, dist_eq_norm] using hdist
    · intro hball
      have hlt : ‖P‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hball
      linarith

end BallDensity
end
