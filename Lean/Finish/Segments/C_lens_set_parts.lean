import Finish.Segments.volume_vertical_strip_line_zero

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Exact C-lens decomposition by the chord abscissa. -/
theorem C_lens_set_parts (R : ℝ) (hR : 0 < R) :
    unitDisk ∩ repC R = CpieceUnit R ∪ CpieceBall R := by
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
  have hdk : d * k = 1 := by dsimp [k]; field_simp [hd.ne']
  have hdist (x : Plane) : ‖x - centerC R‖ ^ 2 = (x 0 - d) ^ 2 + (x 1) ^ 2 := by
    simpa [d] using CHalf_centerC_distSq R x
  have hrel (x : Plane) : ‖x - centerC R‖ ^ 2 - R ^ 2 = ‖x‖ ^ 2 - 1 - 2 * d * (x 0 - k) := by
    rw [hdist x, CHalf_normSq_coords]
    nlinarith [hd2, hdk]
  have hunit (x : Plane) : x ∈ unitDisk ↔ ‖x‖ < 1 := by simp [unitDisk, Metric.mem_ball, dist_zero_right]
  have hrep (x : Plane) : x ∈ repC R ↔ ‖x - centerC R‖ < R := by simp [repC, Metric.mem_ball, dist_eq_norm]
  have hunit_to_rep (x : Plane) (hx : x ∈ unitDisk) (hxk : k ≤ x 0) : x ∈ repC R := by
    rw [hrep]
    have hxnorm : ‖x‖ ^ 2 < 1 := by
      have hn := (hunit x).1 hx
      nlinarith [norm_nonneg x]
    have hmul : 0 ≤ d * (x 0 - k) := mul_nonneg hd.le (sub_nonneg.mpr hxk)
    have hsq : ‖x - centerC R‖ ^ 2 < R ^ 2 := by nlinarith [hrel x, hxnorm, hmul]
    nlinarith [norm_nonneg (x - centerC R), hR, hsq]
  have hrep_to_unit (x : Plane) (hx : x ∈ repC R) (hxk : x 0 ≤ k) : x ∈ unitDisk := by
    rw [hrep] at hx
    rw [hunit]
    have hxnorm : ‖x - centerC R‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (x - centerC R)]
    have hmul : d * (x 0 - k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hxk)
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [hrel x, hxnorm, hmul]
    nlinarith [norm_nonneg x, hsq]
  ext x
  change (x ∈ unitDisk ∧ x ∈ repC R) ↔
    (x ∈ unitDisk ∧ CchordAbscissa R ≤ x 0) ∨ (x ∈ repC R ∧ x 0 ≤ CchordAbscissa R)
  rw [hk]
  constructor
  · rintro ⟨hu, hc⟩
    rcases le_total (x 0) k with hleft | hright
    · exact Or.inr ⟨hc, hleft⟩
    · exact Or.inl ⟨hu, hright⟩
  · rintro (⟨hu, hcut⟩ | ⟨hc, hcut⟩)
    · exact ⟨hu, hunit_to_rep x hu hcut⟩
    · exact ⟨hrep_to_unit x hc hcut, hc⟩

end BallDensity.Finish
end
