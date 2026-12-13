import Finish.BSection.segment_vertical_section

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 2000000



/-- The exact B chord coordinate and both closed-disk vertical sections. -/
theorem Bchord_sections (l R : ℝ) (hl : densityParam l) (hR : 0 < R) :
    chordX l R = -Real.cos (alpha l R) ∧
      Bchord l R =
        Metric.closedBall (0 : Plane) 1 ∩ {x : Plane | x 0 = chordX l R} ∧
      Bchord l R =
        Metric.closedBall (centerB l R) R ∩ {x : Plane | x 0 = chordX l R} := by
  let d : ℝ := Real.sqrt (discr l R)
  let h : ℝ := R * sineA l / d
  let q : ℝ := chordX l R
  let pminus : Plane := Btip l R (-1)
  let pplus : Plane := Btip l R 1
  have hdpos : 0 < d := by
    dsimp [d]
    exact Real.sqrt_pos.2 (discriminant_positive l R hl).2
  have hd2 : d ^ 2 = discr l R := by
    dsimp [d]
    exact Real.sq_sqrt (discriminant_positive l R hl).2.le
  rcases trig_coordinates l R hl hR.le with
    ⟨_, _, _, hcenter, _, _, _, _, _, hcosα⟩
  have hcenter0 : centerB l R 0 = d := by
    have h := BHalf_center_coordinates l R
    simpa [d] using h.1
  have hcenter1 : centerB l R 1 = 0 := (BHalf_center_coordinates l R).2
  have hcosα' : Real.cos (alpha l R) = (l * R - 1) / d := by
    simpa [d] using hcosα
  have hq : chordX l R = -Real.cos (alpha l R) := by
    have hq0 : chordX l R = (1 - l * R) / d := by simp [chordX, d]
    rw [hq0, hcosα']
    ring
  have hpos : 0 < h := by
    dsimp [h]
    have hsine := (angle_constants l hl).2.2.2.2.1
    positivity
  have hm0 : pminus 0 = q := by
    dsimp [pminus, q]
    simp [Btip]
  have hp0 : pplus 0 = q := by
    dsimp [pplus, q]
    simp [Btip]
  have hm1 : pminus 1 = -h := by
    dsimp [pminus, h]
    simp [Btip, d]
    ring
  have hp1 : pplus 1 = h := by
    dsimp [pplus, h]
    simp [Btip, d]
  have hcontacts := (B_two_intersections l R hl hR).2.2.2
  have hcontact : pminus ∈
      Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerB l R) R := by
    dsimp [pminus]
    rw [hcontacts]
    simp
  have hunitnorm : ‖pminus‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hcontact.1
  have hcenternorm : ‖pminus - centerB l R‖ = R := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hcontact.2
  have hunitrad : q ^ 2 + h ^ 2 = 1 := by
    have hs := congrArg (fun z : ℝ => z ^ 2) hunitnorm
    rw [BHalf_norm_sq pminus, hm0, hm1] at hs
    dsimp [q] at hs
    nlinarith
  have hcenterrad : (q - d) ^ 2 + h ^ 2 = R ^ 2 := by
    have hs := congrArg (fun z : ℝ => z ^ 2) hcenternorm
    rw [BHalf_norm_sq (pminus - centerB l R)] at hs
    have h0 : (pminus - centerB l R) 0 = q - d := by
      simp [hm0, hcenter0]
    have h1 : (pminus - centerB l R) 1 = -h := by
      simp [hm1, hcenter1]
    rw [h0, h1] at hs
    nlinarith
  have hunitsec : Metric.closedBall (0 : Plane) 1 ∩
      {x : Plane | x 0 = q} =
      {x : Plane | x 0 = q ∧ x 1 ^ 2 ≤ h ^ 2} := by
    ext x
    change (x ∈ Metric.closedBall (0 : Plane) 1 ∧ x 0 = q) ↔
      (x 0 = q ∧ x 1 ^ 2 ≤ h ^ 2)
    constructor
    · rintro ⟨hx, hx0⟩
      have hn : ‖x‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hs : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
        rw [← BHalf_norm_sq x]
        nlinarith [norm_nonneg x, hn]
      exact ⟨hx0, by rw [← hunitrad, hx0] at hs; nlinarith [hs]⟩
    · rintro ⟨hx0, hx1⟩
      have hs : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
        rw [hx0]
        nlinarith [hunitrad, hx1]
      have hn : ‖x‖ ≤ 1 := by
        have hs' : ‖x‖ ^ 2 ≤ 1 := by
          rw [BHalf_norm_sq x]
          exact hs
        nlinarith [norm_nonneg x, hs']
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hn, hx0⟩
  have hcentersec : Metric.closedBall (centerB l R) R ∩
      {x : Plane | x 0 = q} =
      {x : Plane | x 0 = q ∧ x 1 ^ 2 ≤ h ^ 2} := by
    ext x
    change (x ∈ Metric.closedBall (centerB l R) R ∧ x 0 = q) ↔
      (x 0 = q ∧ x 1 ^ 2 ≤ h ^ 2)
    constructor
    · rintro ⟨hx, hx0⟩
      have hn : ‖x - centerB l R‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hs : (x 0 - d) ^ 2 + x 1 ^ 2 ≤ R ^ 2 := by
        have hs' : ‖x - centerB l R‖ ^ 2 ≤ R ^ 2 :=
          by nlinarith [norm_nonneg (x - centerB l R), hn, hR]
        rw [BHalf_norm_sq (x - centerB l R)] at hs'
        have h0 : (x - centerB l R) 0 = x 0 - d := by
          simp [hcenter0]
        have h1 : (x - centerB l R) 1 = x 1 := by
          simp [hcenter1]
        rw [h0, h1] at hs'
        exact hs'
      refine ⟨hx0, ?_⟩
      rw [← hcenterrad, hx0] at hs
      nlinarith [hs]
    · rintro ⟨hx0, hx1⟩
      have hs : (x 0 - d) ^ 2 + x 1 ^ 2 ≤ R ^ 2 := by
        rw [hx0]
        nlinarith [hcenterrad, hx1]
      have hs' : ‖x - centerB l R‖ ^ 2 ≤ R ^ 2 := by
        rw [BHalf_norm_sq (x - centerB l R)]
        have h0 : (x - centerB l R) 0 = x 0 - d := by simp [hcenter0]
        have h1 : (x - centerB l R) 1 = x 1 := by simp [hcenter1]
        rw [h0, h1]
        exact hs
      have hn : ‖x - centerB l R‖ ≤ R :=
        by nlinarith [norm_nonneg (x - centerB l R), hs', hR]
      exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hn, hx0⟩
  have hsegment := segment_vertical_section pminus pplus q h hpos hm0 hp0 hm1 hp1
  refine ⟨hq, ?_, ?_⟩
  · change segment ℝ pminus pplus =
      Metric.closedBall (0 : Plane) 1 ∩ {x : Plane | x 0 = q}
    calc
      segment ℝ pminus pplus =
          {x : Plane | x 0 = q ∧ x 1 ^ 2 ≤ h ^ 2} := hsegment
      _ = Metric.closedBall (0 : Plane) 1 ∩ {x : Plane | x 0 = q} :=
        hunitsec.symm
  · change segment ℝ pminus pplus =
      Metric.closedBall (centerB l R) R ∩ {x : Plane | x 0 = q}
    calc
      segment ℝ pminus pplus =
          {x : Plane | x 0 = q ∧ x 1 ^ 2 ≤ h ^ 2} := hsegment
      _ = Metric.closedBall (centerB l R) R ∩ {x : Plane | x 0 = q} :=
        hcentersec.symm

end BallDensity.Finish
end
