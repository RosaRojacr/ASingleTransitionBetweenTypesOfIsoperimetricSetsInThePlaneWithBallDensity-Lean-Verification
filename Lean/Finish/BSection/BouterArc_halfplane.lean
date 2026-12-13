import Finish.BSection.BunitArc_halfplane

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 2000000


/-- The exterior B circle is the right signed half-plane cut, including its
contact endpoints. -/
theorem BouterArc_halfplane (l R : ℝ) (hl : densityParam l) (hR : 0 < R) :
    BouterArc l R =
      Metric.sphere (centerB l R) R ∩ {x : Plane | chordX l R ≤ x 0} := by
  let d : ℝ := Real.sqrt (discr l R)
  have hdpos : 0 < d := by
    dsimp [d]
    exact Real.sqrt_pos.2 (discriminant_positive l R hl).2
  rcases trig_coordinates l R hl hR.le with
    ⟨_, _, _, hcenter, _, hcosβ, _, _, _, _⟩
  have hcenter' : centerB l R = d • e1 := by simpa [d] using hcenter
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
  have hqBeta : chordX l R = d - R * Real.cos (beta l R) := by
    have hq0 : chordX l R = (1 - l * R) / d := by simp [chordX, d]
    rw [hcosβ', hq0]
    field_simp [hdpos.ne']
    have hd2 : d ^ 2 = R ^ 2 - 2 * l * R + 1 := by
      dsimp [d]
      rw [Real.sq_sqrt (discriminant_positive l R hl).2.le]
      unfold discr
      ring
    nlinarith [hd2]
  have hqLine : chordX l R = d + R * (l - R) / d := by
    rw [hqBeta, hcosβ']
    field_simp [hdpos.ne']
    ring
  have hcuts :
      {x : Plane | Real.cos (Real.pi - beta l R) ≤ (x 0 - d) / R} =
        {x : Plane | chordX l R ≤ x 0} := by
    ext x
    simp only [Set.mem_setOf_eq]
    rw [hcosT]
    constructor
    · intro hcut
      have h1 := (le_div_iff₀ hR).1 hcut
      have h2 : (R * (l - R)) / d ≤ x 0 - d := by
        convert h1 using 1 <;> ring
      rw [hqLine]
      linarith
    · intro hcut
      have h2 : (R * (l - R)) / d ≤ x 0 - d := by
        rw [hqLine] at hcut
        linarith
      have h1 : ((l - R) / d) * R ≤ x 0 - d := by
        convert h2 using 1 <;> ring
      exact (le_div_iff₀ hR).2 h1
  have hsweep := signed_circle_cut_sweep d R 1 (Real.pi - beta l R)
    hR (by norm_num) ht0 htπ
  calc
    BouterArc l R = closedSweep (centerB l R) R 1 (Real.pi - beta l R) :=
      BouterArc_sweep l R hl hR
    _ = Metric.sphere (centerB l R) R ∩
        {x : Plane | chordX l R ≤ x 0} := by
      rw [hcenter']
      simpa only [one_mul, hcuts] using hsweep.symm

#print axioms BunitArc_halfplane
#print axioms BouterArc_halfplane
#print axioms Bchord_sections
#print axioms segment_vertical_section

end BallDensity.Finish

end
