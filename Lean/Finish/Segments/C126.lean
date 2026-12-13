import Finish.Segments.C125

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Exact decomposition and cap areas for the C lens. -/
theorem C126 : ContractCheck.targetC126 := by
  intro R hR
  let d : ℝ := Real.sqrt (1 + R ^ 2)
  let k : ℝ := 1 / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hd2 : d ^ 2 = 1 + R ^ 2 := by
    dsimp [d]
    exact Real.sq_sqrt (by positivity)
  have hk : CchordAbscissa R = k := by
    have he1 : ‖(e1 : Plane)‖ = 1 := by simp [e1]
    have hnorm : ‖centerC R‖ = d := by
      calc
        ‖centerC R‖ = ‖Real.sqrt (1 + R ^ 2)‖ * ‖e1‖ := by rw [centerC, norm_smul]
        _ = d := by rw [he1]; simp [d]
    change 1 / ‖centerC R‖ = k
    rw [hnorm]
  have hangle : angleC R = Real.pi / 2 - Real.arctan R := rfl
  have ht : Real.pi / 2 - angleC R = Real.arctan R := by
    rw [hangle]
    ring
  have htIcc : Real.pi / 2 - angleC R ∈ Set.Icc 0 Real.pi := by
    rw [ht]
    constructor
    · exact (Real.arctan_pos.mpr hR).le
    · nlinarith [Real.arctan_lt_pi_div_two R, Real.pi_pos]
  have hcosT :
      Real.cos (Real.pi / 2 - angleC R) = CchordAbscissa R := by
    rw [ht, Real.cos_arctan, hk]
  have hcosA : Real.cos (angleC R) = R / d := by
    rw [hangle, Real.cos_pi_div_two_sub, Real.sin_arctan]
  have hcut : CchordAbscissa R = d - R * Real.cos (angleC R) := by
    rw [hk, hcosA]
    dsimp [k]
    field_simp [hd.ne']
    nlinarith [hd2]
  have hcenter0 : centerC R 0 = d := by simp [centerC, e1, d]
  have hunitVolume :
      (volume : Measure Plane) (CpieceUnit R) =
        ENNReal.ofReal (seg (Real.pi / 2 - angleC R)) := by
    change (volume : Measure Plane) (Metric.ball (0 : Plane) 1 ∩
      {x : Plane | CchordAbscissa R ≤ x 0}) = _
    rw [← hcosT]
    simpa using volume_ball_right_cap (0 : Plane) 1
      (Real.pi / 2 - angleC R) (by norm_num) htIcc
  have hangleIcc : angleC R ∈ Set.Icc 0 Real.pi := by
    rw [hangle]
    constructor
    · nlinarith [Real.arctan_lt_pi_div_two R, Real.pi_pos]
    · nlinarith [Real.arctan_pos.mpr hR, Real.pi_pos]
  have hballVolume :
      (volume : Measure Plane) (CpieceBall R) =
        ENNReal.ofReal (R ^ 2 * seg (angleC R)) := by
    change (volume : Measure Plane) (Metric.ball (centerC R) R ∩
      {x : Plane | x 0 ≤ CchordAbscissa R}) = _
    rw [hcut]
    simpa [hcenter0] using volume_ball_left_cap (centerC R) R (angleC R) hR hangleIcc
  have hnull :
      (volume : Measure Plane) (CpieceUnit R ∩ CpieceBall R) = 0 := by
    apply measure_mono_null ?_ (volume_vertical_strip_line_zero k (-1) 1)
    intro x hx
    change (x ∈ unitDisk ∧ CchordAbscissa R ≤ x 0) ∧
      (x ∈ repC R ∧ x 0 ≤ CchordAbscissa R) at hx
    rcases hx with ⟨⟨hu, hcutRight⟩, ⟨_, hcutLeft⟩⟩
    have hx0 : x 0 = k := by
      rw [hk] at hcutRight hcutLeft
      exact le_antisymm hcutLeft hcutRight
    have hnorm : ‖x‖ < 1 := by
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hu
    have hxball : x ∈ Metric.closedBall (0 : Plane) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm.le
    have hcoord : x 0 = 1 / Real.sqrt (1 + R ^ 2) := by
      calc
        x 0 = k := hx0
        _ = 1 / Real.sqrt (1 + R ^ 2) := by dsimp [k, d]
    have hchord : x ∈ segment ℝ (Ctip R (-1)) (Ctip R 1) := by
      rw [Cchord_section R hR]
      exact ⟨hxball, hcoord⟩
    have hline : x 0 = k := by
      have hsection := hchord
      rw [Cchord_section R hR] at hsection
      calc
        x 0 = 1 / Real.sqrt (1 + R ^ 2) := hsection.2
        _ = k := by dsimp [k, d]
    have hnormsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x, hnorm]
    have hcoords := CHalf_normSq_coords x
    have hy2 : x 1 ^ 2 ≤ 1 := by nlinarith [hcoords, sq_nonneg (x 0)]
    have hy : x 1 ∈ Set.Icc (-1) 1 := by
      constructor <;> nlinarith [hy2, sq_nonneg (x 1 + 1), sq_nonneg (x 1 - 1)]
    exact ⟨hline, hy⟩
  exact ⟨C_lens_set_parts R hR, hnull, hunitVolume, hballVolume⟩

#check ContractCheck.targetC125
#check ContractCheck.targetC126
#print axioms C_lens_set_parts
#print axioms volume_sphere_zero
#print axioms circularSegment_open_cap_volume
#print axioms volume_ball_right_cap
#print axioms volume_ball_left_cap
#print axioms volume_vertical_strip_line_zero
#print axioms B_segment_set_parts
#print axioms C125
#print axioms C126

end BallDensity.Finish

end
