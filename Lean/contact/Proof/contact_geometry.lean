import contact.Proof.axis_contact_inner

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C072
 theorem contact_geometry :
    (∀ l R : ℝ, (0 < l ∧ l < 1) → 0 < R →
      (R - 1) ^ 2 < ‖centerB l R‖ ^ 2 ∧
      ‖centerB l R‖ ^ 2 < (R + 1) ^ 2 ∧
      contactLaw (centerB l R) R l ∧ unitDisk ⊆ repB l R) ∧
    (∀ R : ℝ, 0 < R →
      ‖centerC R‖ ^ 2 = 1 + R ^ 2 ∧ contactLaw (centerC R) R 0) := by
  constructor
  · intro l R hl hR
    rcases hl with ⟨hl0, hl1⟩
    let d : ℝ := Real.sqrt (R ^ 2 + 1 - 2 * l * R)
    let x : ℝ := (1 - l * R) / d
    let y : ℝ := R * sineA l / d
    have hrad : 0 < R ^ 2 + 1 - 2 * l * R := by
      nlinarith [sq_nonneg (R - l), mul_pos hR (sub_pos.mpr hl1)]
    have hd : 0 < d := by dsimp [d]; exact Real.sqrt_pos.mpr hrad
    have hdsq : d ^ 2 = R ^ 2 + 1 - 2 * l * R := by
      dsimp [d]
      exact Real.sq_sqrt (le_of_lt hrad)
    have hsin : 0 < sineA l := (angle_constants l ⟨hl0, hl1⟩).2.2.2.2.1
    have hy : 0 < y := by dsimp [y]; positivity
    have hs2 : sineA l ^ 2 = 1 - l ^ 2 := by
      have h := (angle_constants l ⟨hl0, hl1⟩).2.2.2.2.2
      dsimp [sineA] at h ⊢
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - l ^ 2)]
    have hunit : x ^ 2 + y ^ 2 = 1 := by
      dsimp [x, y]
      field_simp [ne_of_gt hd]
      rw [hdsq, hs2]
      ring
    have hcontact : x * d = (1 + d ^ 2 - R ^ 2) / 2 := by
      dsimp [x]
      rw [div_mul_cancel₀ _ (ne_of_gt hd), hdsq]
      ring
    have hsecond : (x - d) ^ 2 + y ^ 2 = R ^ 2 := by
      nlinarith [hunit, hcontact]
    have hcenter : ‖centerB l R‖ ^ 2 = d ^ 2 := by
      rw [centerB, axis_center_norm_sq]
    have htri1 : (R - 1) ^ 2 < d ^ 2 := by
      rw [hdsq]
      nlinarith [mul_pos hR (sub_pos.mpr hl1)]
    have htri2 : d ^ 2 < (R + 1) ^ 2 := by
      rw [hdsq]
      nlinarith [mul_pos hR (by linarith : 0 < 1 + l)]
    have hset : contacts (centerB l R) R = {axisPoint x y, axisPoint x (-y)} := by
      simpa [centerB, d] using axis_contact_set hd hR hy hunit hcontact hsecond
    have hdistinct : axisPoint x y ≠ axisPoint x (-y) := by
      intro heq
      have hc := congrArg (fun z : Plane => z 1) heq
      simp [axisPoint] at hc
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hcenter] using htri1
    · simpa [hcenter] using htri2
    · refine ⟨⟨axisPoint x y, axisPoint x (-y), hdistinct, hset⟩, ?_⟩
      intro z hz
      have hkn : (1 + R ^ 2 - d ^ 2) / 2 = R * l := by
        rw [hdsq]
        ring
      have hdnorm : ‖d • e1‖ ^ 2 = d ^ 2 := by
        simpa [centerB, d] using hcenter
      have hz' : z ∈ contacts (d • e1) R := by simpa [centerB, d] using hz
      have hresult := axis_contact_inner z hz' hdnorm hkn
      simpa [centerB, d] using hresult
    · intro z hz
      exact Or.inl hz
  · intro R hR
    let d : ℝ := Real.sqrt (1 + R ^ 2)
    let x : ℝ := 1 / d
    let y : ℝ := R / d
    have hd : 0 < d := by dsimp [d]; positivity
    have hdsq : d ^ 2 = 1 + R ^ 2 := by
      dsimp [d]
      exact Real.sq_sqrt (by positivity)
    have hy : 0 < y := by dsimp [y]; positivity
    have hunit : x ^ 2 + y ^ 2 = 1 := by
      dsimp [x, y]
      field_simp [ne_of_gt hd]
      rw [hdsq]
    have hcontact : x * d = (1 + d ^ 2 - R ^ 2) / 2 := by
      dsimp [x]
      rw [div_mul_cancel₀ _ (ne_of_gt hd), hdsq]
      ring
    have hsecond : (x - d) ^ 2 + y ^ 2 = R ^ 2 := by
      nlinarith [hunit, hcontact]
    have hcenter : ‖centerC R‖ ^ 2 = d ^ 2 := by
      rw [centerC, axis_center_norm_sq]
    have hset : contacts (centerC R) R = {axisPoint x y, axisPoint x (-y)} := by
      simpa [centerC, d] using axis_contact_set hd hR hy hunit hcontact hsecond
    have hdistinct : axisPoint x y ≠ axisPoint x (-y) := by
      intro heq
      have hc := congrArg (fun z : Plane => z 1) heq
      simp [axisPoint] at hc
      linarith
    refine ⟨?_, ?_⟩
    · rw [centerC, axis_center_norm_sq]
      exact hdsq
    · refine ⟨⟨axisPoint x y, axisPoint x (-y), hdistinct, hset⟩, ?_⟩
      intro z hz
      have hkn : (1 + R ^ 2 - d ^ 2) / 2 = R * 0 := by
        rw [hdsq]
        ring
      have hz' : z ∈ contacts (d • e1) R := by simpa [centerC, d] using hz
      have hresult := axis_contact_inner z hz' hcenter hkn
      simpa [centerC, d] using hresult

end BallDensity

end
