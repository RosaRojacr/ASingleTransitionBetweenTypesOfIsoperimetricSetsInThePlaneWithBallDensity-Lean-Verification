import Finish.BGeom.unit_circle_open_cut_scalar

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- The exposed unit-circle arc is the signed alpha sweep. -/
theorem BunitArc_sweep (l R : ℝ) (hl : densityParam l) (hR : 0 < R) :
    BunitArc l R = closedSweep 0 1 (-1) (alpha l R) := by
  let d : ℝ := Real.sqrt (discr l R)
  have hdpos : 0 < d := by
    dsimp [d]
    exact Real.sqrt_pos.2 (discriminant_positive l R hl).2
  have hd2 : d ^ 2 = discr l R := by
    dsimp [d]
    exact Real.sq_sqrt (discriminant_positive l R hl).2.le
  rcases trig_coordinates l R hl hR.le with
    ⟨_, _, _, hcenter, _, _, _, _, _, hcosα⟩
  have hcenter' : centerB l R = d • e1 := by
    simpa [d] using hcenter
  have hcosα' : Real.cos (alpha l R) = (l * R - 1) / d := by
    simpa [d] using hcosα
  have hbetaRange : beta l R ∈ Set.Ioc 0 (Real.pi - angleA l) :=
    ((beta_inverse l hl).2.1 R hR.le).2.1
  have ha := (angle_constants l hl).1
  have hα0 : 0 ≤ alpha l R := by
    unfold alpha
    linarith [hbetaRange.1]
  have hαπ : alpha l R ≤ Real.pi := by
    unfold alpha
    linarith [hbetaRange.2]
  have hq0 : chordX l R = (1 - l * R) / d := by
    simp [chordX, d]
  have hqα : chordX l R = -Real.cos (alpha l R) := by
    rw [hq0, hcosα']
    ring
  have hq : chordX l R = (1 + d ^ 2 - R ^ 2) / (2 * d) := by
    rw [hq0]
    field_simp [hdpos.ne']
    have hd2' : d ^ 2 = R ^ 2 - 2 * l * R + 1 := by
      simpa [discr] using hd2
    nlinarith [hd2']
  have hdistCoord (P : Plane) :
      ‖P - centerB l R‖ ^ 2 =
        (P 0 - d) ^ 2 + (P 1) ^ 2 := by
    rw [BHalf_norm_sq (P - centerB l R)]
    have h0 : (P - centerB l R) 0 = P 0 - d := by
      rw [hcenter']
      simp [e1]
    have h1 : (P - centerB l R) 1 = P 1 := by
      rw [hcenter']
      simp [e1]
    rw [h0, h1]
  have hcut : BunitArc l R =
      Metric.sphere (0 : Plane) 1 ∩ {P : Plane | P 0 ≤ chordX l R} := by
    ext P
    change P ∈ Metric.sphere (0 : Plane) 1 \ Metric.ball (centerB l R) R ↔
      P ∈ Metric.sphere (0 : Plane) 1 ∧ P 0 ≤ chordX l R
    constructor
    · rintro ⟨hs, hnot⟩
      have hnorm : ‖P‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hs
      have hunit : P 0 ^ 2 + P 1 ^ 2 = 1 := by
        have h := BHalf_norm_sq P
        rw [hnorm] at h
        nlinarith
      constructor
      · exact hs
      · by_contra hx
        have hx' : chordX l R < P 0 := lt_of_not_ge hx
        have hstrict : (P 0 - d) ^ 2 + (P 1) ^ 2 < R ^ 2 :=
          (unit_circle_open_cut_scalar (P 0) (P 1) d R hdpos hunit).2
            (by rw [← hq]; exact hx')
        have hnormlt : ‖P - centerB l R‖ < R := by
          have hsq := hdistCoord P
          have hnormsq : ‖P - centerB l R‖ ^ 2 < R ^ 2 := by
            rw [hsq]
            exact hstrict
          nlinarith [norm_nonneg (P - centerB l R), hnormsq, hR]
        have hball : P ∈ Metric.ball (centerB l R) R := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact hnormlt
        exact hnot hball
    · rintro ⟨hs, hx⟩
      refine ⟨hs, ?_⟩
      intro hball
      have hnormlt : ‖P - centerB l R‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hball
      have hstrict : (P 0 - d) ^ 2 + (P 1) ^ 2 < R ^ 2 := by
        have hsq := hdistCoord P
        rw [← hsq]
        nlinarith [norm_nonneg (P - centerB l R), hnormlt, hR]
      have hnorm : ‖P‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hs
      have hunit : P 0 ^ 2 + P 1 ^ 2 = 1 := by
        have h := BHalf_norm_sq P
        rw [hnorm] at h
        nlinarith
      have hx' : (1 + d ^ 2 - R ^ 2) / (2 * d) < P 0 :=
        (unit_circle_open_cut_scalar (P 0) (P 1) d R hdpos hunit).1 hstrict
      rw [← hq] at hx'
      exact (not_lt_of_ge hx) hx'
  have hcutset :
      {P : Plane | Real.cos (alpha l R) ≤
          (-1 : ℝ) * ((P 0 - 0) / 1)} =
        {P : Plane | P 0 ≤ chordX l R} := by
    ext P
    simp only [Set.mem_setOf_eq]
    have hsign : (-1 : ℝ) * ((P 0 - 0) / 1) = -P 0 := by ring
    rw [hsign]
    constructor <;> intro h <;> nlinarith [hqα]
  have hsweep := signed_circle_cut_sweep 0 1 (-1) (alpha l R)
    (by norm_num) (by norm_num) hα0 hαπ
  rw [hcut, ← hcutset]
  simpa using hsweep

end BallDensity.Finish
end
