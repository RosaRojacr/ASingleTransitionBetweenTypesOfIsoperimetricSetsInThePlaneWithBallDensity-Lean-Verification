import Finish.Segments.C_lens_set_parts

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Split the B lens at its exact common chord abscissa. -/
theorem B_segment_set_parts (l R : ℝ) (hl : densityParam l) (hR : 0 < R) :
    repB l R = BpieceUnit l R ∪ BpieceBall l R := by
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
    have h1 : (x - centerB l R) 1 = x 1 := by
      have hh := hcenter.2
      simp [hh]
    rw [h0, h1]
  have hrel (x : Plane) :
      ‖x - centerB l R‖ ^ 2 - R ^ 2 =
        ‖x‖ ^ 2 - 1 - 2 * d * (x 0 - chordX l R) := by
    rw [hdist x, BHalf_norm_sq]
    nlinarith [hdrel, hdq]
  have hunit (x : Plane) : x ∈ unitDisk ↔ ‖x‖ < 1 := by
    simp [unitDisk, Metric.mem_ball, dist_zero_right]
  have hball (x : Plane) : x ∈ Metric.ball (centerB l R) R ↔
      ‖x - centerB l R‖ < R := by
    simp [Metric.mem_ball, dist_eq_norm]
  have hunit_to_ball (x : Plane) (hx : x ∈ unitDisk)
      (hxq : chordX l R ≤ x 0) : x ∈ Metric.ball (centerB l R) R := by
    rw [hball]
    have hxnorm : ‖x‖ ^ 2 < 1 := by
      have hn := (hunit x).1 hx
      nlinarith [norm_nonneg x]
    have hmul : 0 ≤ d * (x 0 - chordX l R) :=
      mul_nonneg hd.le (sub_nonneg.mpr hxq)
    have hsq : ‖x - centerB l R‖ ^ 2 < R ^ 2 := by
      nlinarith [hrel x, hxnorm, hmul]
    nlinarith [norm_nonneg (x - centerB l R), hsq, hR]
  have hball_to_unit (x : Plane) (hx : x ∈ Metric.ball (centerB l R) R)
      (hxq : x 0 ≤ chordX l R) : x ∈ unitDisk := by
    rw [hunit]
    have hxnorm : ‖x - centerB l R‖ ^ 2 < R ^ 2 := by
      have hn := (hball x).1 hx
      nlinarith [norm_nonneg (x - centerB l R)]
    have hmul : d * (x 0 - chordX l R) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hxq)
    have hsq : ‖x‖ ^ 2 < 1 := by
      nlinarith [hrel x, hxnorm, hmul]
    nlinarith [norm_nonneg x, hsq]
  ext x
  change (x ∈ unitDisk ∨ x ∈ Metric.ball (centerB l R) R) ↔
    (x ∈ unitDisk ∧ x 0 ≤ chordX l R) ∨
      (x ∈ Metric.ball (centerB l R) R ∧ chordX l R ≤ x 0)
  constructor
  · rintro (hu | hb)
    · by_cases hcut : x 0 ≤ chordX l R
      · exact Or.inl ⟨hu, hcut⟩
      · exact Or.inr ⟨hunit_to_ball x hu (le_of_not_ge hcut), le_of_not_ge hcut⟩
    · by_cases hcut : x 0 ≤ chordX l R
      · exact Or.inl ⟨hball_to_unit x hb hcut, hcut⟩
      · exact Or.inr ⟨hb, le_of_not_ge hcut⟩
  · rintro (⟨hu, _⟩ | ⟨hb, _⟩)
    · exact Or.inl hu
    · exact Or.inr hb

end BallDensity.Finish
end
