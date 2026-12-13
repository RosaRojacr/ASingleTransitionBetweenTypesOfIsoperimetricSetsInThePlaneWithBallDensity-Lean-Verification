import Finish.BGeom.BinnerArc_sweep

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000



/-- The exterior portion of the B circle is the reflex signed sweep. -/
theorem BouterArc_sweep (l R : ℝ) (hl : densityParam l) (hR : 0 < R) :
    BouterArc l R =
      closedSweep (centerB l R) R 1 (Real.pi - beta l R) := by
  let d : ℝ := Real.sqrt (discr l R)
  have hdpos : 0 < d := by
    dsimp [d]
    exact Real.sqrt_pos.2 (discriminant_positive l R hl).2
  have hd2 : d ^ 2 = discr l R := by
    dsimp [d]
    exact Real.sq_sqrt (discriminant_positive l R hl).2.le
  rcases trig_coordinates l R hl hR.le with
    ⟨_, _, _, hcenter, _, hcosβ, _, _, _, _⟩
  have hcenter' : centerB l R = d • e1 := by
    simpa [d] using hcenter
  have hcosβ' : Real.cos (beta l R) = (R - l) / d := by
    simpa [d] using hcosβ
  have hbetaRange : beta l R ∈ Set.Ioc 0 (Real.pi - angleA l) :=
    ((beta_inverse l hl).2.1 R hR.le).2.1
  have hbeta0 : 0 ≤ beta l R := hbetaRange.1.le
  have hbetapi : beta l R ≤ Real.pi := by
    have ha := (angle_constants l hl).1
    linarith [hbetaRange.2]
  have ht0 : 0 ≤ Real.pi - beta l R := by linarith
  have htπ : Real.pi - beta l R ≤ Real.pi := by linarith
  have hcosT : Real.cos (Real.pi - beta l R) = (l - R) / d := by
    rw [Real.cos_pi_sub, hcosβ']
    ring
  have hcircle_coord (P : Plane)
      (hs : P ∈ Metric.sphere (d • e1) R) :
      (P 0 - d) ^ 2 + (P 1) ^ 2 = R ^ 2 := by
    have hdist : ‖P - d • e1‖ = R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hs
    have hsq := congrArg (fun z : ℝ => z ^ 2) hdist
    rw [BHalf_norm_sq (P - d • e1)] at hsq
    have h0 : (P - d • e1) 0 = P 0 - d := by simp [e1]
    have h1 : (P - d • e1) 1 = P 1 := by simp [e1]
    rw [h0, h1] at hsq
    exact hsq
  have hcutset :
      {P : Plane | Real.cos (Real.pi - beta l R) ≤
          (P 0 - d) / R} =
        {P : Plane | (l - R) / d ≤ (P 0 - d) / R} := by
    ext P
    simp only [Set.mem_setOf_eq]
    rw [hcosT]
  have hclosed : BouterArc l R =
      Metric.sphere (d • e1) R ∩
        {P : Plane | (l - R) / d ≤ (P 0 - d) / R} := by
    ext P
    change P ∈ Metric.sphere (centerB l R) R \ unitDisk ↔
      P ∈ Metric.sphere (d • e1) R ∧ (l - R) / d ≤ (P 0 - d) / R
    rw [hcenter']
    constructor
    · rintro ⟨hs, hnot⟩
      have hcoord := hcircle_coord P hs
      have hnorm : 1 ≤ ‖P‖ := by
        by_contra h
        apply hnot
        have hball : P ∈ unitDisk := by
          rw [unitDisk, Metric.mem_ball, dist_zero_right]
          exact lt_of_not_ge h
        exact hball
      have hnormsq : 1 ≤ P 0 ^ 2 + P 1 ^ 2 := by
        have hnormeq := BHalf_norm_sq P
        nlinarith [norm_nonneg P, hnorm, hnormeq]
      have hd2' : d ^ 2 = R ^ 2 - 2 * l * R + 1 := by
        simpa [discr] using hd2
      have hmul : R * (l - R) ≤ d * (P 0 - d) := by
        nlinarith [hcoord, hnormsq, hd2']
      have hcut : (l - R) / d ≤ (P 0 - d) / R := by
        have h2 : (R * (l - R)) / d ≤ P 0 - d := by
          apply (div_le_iff₀ hdpos).2
          nlinarith [hmul]
        have h3 : ((l - R) / d) * R ≤ P 0 - d := by
          convert h2 using 1 <;> ring
        exact (le_div_iff₀ hR).2 h3
      exact ⟨hs, hcut⟩
    · rintro ⟨hs, hcut⟩
      have hcoord := hcircle_coord P hs
      have h1 := (le_div_iff₀ hR).1 hcut
      have h2 : (R * (l - R)) / d ≤ P 0 - d := by
        convert h1 using 1 <;> ring
      have hmul : R * (l - R) ≤ d * (P 0 - d) := by
        have htmp := (div_le_iff₀ hdpos).1 h2
        nlinarith [htmp]
      have hd2' : d ^ 2 = R ^ 2 - 2 * l * R + 1 := by
        simpa [discr] using hd2
      have hnormsq : 1 ≤ P 0 ^ 2 + P 1 ^ 2 := by
        nlinarith [hcoord, hd2', hmul]
      have hnot : P ∉ unitDisk := by
        intro hball
        have hlt : ‖P‖ < 1 := by
          simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hball
        have hnormeq := BHalf_norm_sq P
        nlinarith [norm_nonneg P, hnormeq, hnormsq]
      exact ⟨hs, hnot⟩
  have hsweep := signed_circle_cut_sweep d R 1 (Real.pi - beta l R)
    hR (by norm_num) ht0 htπ
  rw [hclosed, hcenter', ← hcutset]
  simpa only [one_mul] using hsweep

end BallDensity.Finish
end
