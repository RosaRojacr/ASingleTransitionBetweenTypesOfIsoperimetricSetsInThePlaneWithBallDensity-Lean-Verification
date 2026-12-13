import Finish.Segments.B_segment_set_parts

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Exact B-lens decomposition, null overlap, and segment areas. -/
theorem C125 : ContractCheck.targetC125 := by
  intro l R hl hR
  let d : ℝ := Real.sqrt (discr l R)
  have hd : 0 < d := by
    dsimp [d]
    exact Real.sqrt_pos.2 (discriminant_positive l R hl).2
  have hd2 : d ^ 2 = discr l R := by
    dsimp [d]
    exact Real.sq_sqrt (discriminant_positive l R hl).2.le
  have hcenter := BHalf_center_coordinates l R
  have hcenter0 : centerB l R 0 = d := by simpa [d] using hcenter.1
  have hq0 : chordX l R = (1 - l * R) / d := by simp [chordX, d]
  have hdq : d * chordX l R = 1 - l * R := by
    rw [hq0]
    field_simp [hd.ne']
  have hdrel : d ^ 2 - R ^ 2 = 1 - 2 * l * R := by
    rw [hd2]
    unfold discr
    ring
  have hdist (x : Plane) :
      ‖x - centerB l R‖ ^ 2 = (x 0 - d) ^ 2 + (x 1) ^ 2 := by
    rw [BHalf_norm_sq]
    have h0 : (x - centerB l R) 0 = x 0 - d := by simp [hcenter0]
    have h1 : (x - centerB l R) 1 = x 1 := by simp [hcenter.2]
    rw [h0, h1]
  have hrel (x : Plane) :
      ‖x - centerB l R‖ ^ 2 - R ^ 2 =
        ‖x‖ ^ 2 - 1 - 2 * d * (x 0 - chordX l R) := by
    rw [hdist x, BHalf_norm_sq]
    nlinarith [hdrel, hdq]
  have hbetaRange : beta l R ∈ Set.Ioc 0 (Real.pi - angleA l) :=
    ((beta_inverse l hl).2.1 R hR.le).2.1
  have hangleA : 0 < angleA l := (angle_constants l hl).1
  have halpha0 : 0 ≤ alpha l R := by
    unfold alpha
    linarith [hbetaRange.1]
  have halphapi : alpha l R ≤ Real.pi := by
    unfold alpha
    linarith [hbetaRange.2]
  have halphaIcc : alpha l R ∈ Set.Icc 0 Real.pi := ⟨halpha0, halphapi⟩
  have hbeta0 : 0 ≤ beta l R := hbetaRange.1.le
  have hbetapi : beta l R ≤ Real.pi := by linarith [hbetaRange.2, hangleA]
  have hpiBetaIcc : Real.pi - beta l R ∈ Set.Icc 0 Real.pi := by
    constructor <;> linarith
  have hunitArea :
      (volume : Measure Plane) (BpieceUnit l R) =
        ENNReal.ofReal (seg (alpha l R)) := by
    have hcut := (Bchord_sections l R hl hR).1
    change (volume : Measure Plane) (Metric.ball (0 : Plane) 1 ∩
      {x : Plane | x 0 ≤ chordX l R}) = _
    rw [hcut]
    simpa using volume_ball_left_cap (0 : Plane) 1 (alpha l R) (by norm_num) halphaIcc
  have hcosBetaRaw := (trig_coordinates l R hl hR.le)
  rcases hcosBetaRaw with ⟨_, _, _, _, _, hcosBeta, _, _, _, _⟩
  have hcosBeta : Real.cos (beta l R) = (R - l) / d := by
    simpa [d] using hcosBeta
  have hcosPiBeta : Real.cos (Real.pi - beta l R) = (l - R) / d := by
    rw [Real.cos_pi_sub, hcosBeta]
    ring
  have hqLine : chordX l R = d + R * Real.cos (Real.pi - beta l R) := by
    have hq : chordX l R = (1 - l * R) / d := hq0
    have hd2' : d ^ 2 = R ^ 2 - 2 * l * R + 1 := by
      rw [hd2]
      unfold discr
      ring
    rw [hcosPiBeta, hq]
    field_simp [hd.ne']
    nlinarith [hd2']
  have hballArea :
      (volume : Measure Plane) (BpieceBall l R) =
        ENNReal.ofReal (R ^ 2 * seg (Real.pi - beta l R)) := by
    change (volume : Measure Plane) (Metric.ball (centerB l R) R ∩
      {x : Plane | chordX l R ≤ x 0}) = _
    rw [hqLine]
    simpa [hcenter0] using volume_ball_right_cap (centerB l R) R
      (Real.pi - beta l R) hR hpiBetaIcc
  have hnull :
      (volume : Measure Plane) (BpieceUnit l R ∩ BpieceBall l R) = 0 := by
    apply measure_mono_null ?_ (volume_vertical_strip_line_zero (chordX l R) (-1) 1)
    intro x hx
    change (x ∈ unitDisk ∧ x 0 ≤ chordX l R) ∧
      (x ∈ Metric.ball (centerB l R) R ∧ chordX l R ≤ x 0) at hx
    rcases hx with ⟨⟨hu, hcutL⟩, ⟨_, hcutR⟩⟩
    have hx0 : x 0 = chordX l R := le_antisymm hcutL hcutR
    have hnorm : ‖x‖ < 1 := by
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hu
    have hxball : x ∈ Metric.closedBall (0 : Plane) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm.le
    have hchord : x ∈ Bchord l R := by
      rw [(Bchord_sections l R hl hR).2.1]
      exact ⟨hxball, hx0⟩
    have hline : x 0 = chordX l R := by
      have hsection := hchord
      rw [(Bchord_sections l R hl hR).2.1] at hsection
      exact hsection.2
    have hnormsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x, hnorm]
    have hcoords := BHalf_norm_sq x
    have hy2 : x 1 ^ 2 ≤ 1 := by nlinarith [hcoords, sq_nonneg (x 0)]
    have hy : x 1 ∈ Set.Icc (-1) 1 := by
      constructor <;> nlinarith [hy2, sq_nonneg (x 1 + 1), sq_nonneg (x 1 - 1)]
    exact ⟨hline, hy⟩
  exact ⟨B_segment_set_parts l R hl hR, hnull, hunitArea, hballArea⟩

end BallDensity.Finish
end
