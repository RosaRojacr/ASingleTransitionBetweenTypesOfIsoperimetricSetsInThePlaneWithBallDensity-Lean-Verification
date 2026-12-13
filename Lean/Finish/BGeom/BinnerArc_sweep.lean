import Finish.BGeom.signed_circle_cut_sweep

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000



/-- The closed unit-disk portion of the B circle is its signed beta sweep. -/
theorem BinnerArc_sweep (l R : ℝ) (hl : densityParam l) (hR : 0 < R) :
    BinnerArc l R =
      closedSweep (centerB l R) R (-1) (beta l R) := by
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
  have hq0 : chordX l R = (1 - l * R) / d := by
    simp [chordX, d]
  have hq : chordX l R = d - R * Real.cos (beta l R) := by
    rw [hcosβ', hq0]
    field_simp [hdpos.ne']
    have hd2' : d ^ 2 = R ^ 2 - 2 * l * R + 1 := by
      simpa [discr] using hd2
    nlinarith [hd2']
  have hclosed : BinnerArc l R =
      Metric.sphere (d • e1) R ∩ {P : Plane | P 0 ≤ chordX l R} := by
    ext P
    change P ∈ Metric.sphere (centerB l R) R ∩
        Metric.closedBall (0 : Plane) 1 ↔
      P ∈ Metric.sphere (d • e1) R ∧ P 0 ≤ chordX l R
    rw [hcenter']
    constructor
    · rintro ⟨hs, hball⟩
      have hsB : P ∈ Metric.sphere (centerB l R) R := by
        simpa [hcenter'] using hs
      exact ⟨hs, (BHalf_Bcircle_cut l R P hl hR hsB).1 hball⟩
    · rintro ⟨hs, hx⟩
      have hsB : P ∈ Metric.sphere (centerB l R) R := by
        simpa [hcenter'] using hs
      exact ⟨hs, (BHalf_Bcircle_cut l R P hl hR hsB).2 hx⟩
  have hcuts :
      {P : Plane | Real.cos (beta l R) ≤
          (-1 : ℝ) * ((P 0 - d) / R)} =
        {P : Plane | P 0 ≤ chordX l R} := by
    ext P
    simp only [Set.mem_setOf_eq]
    have hsign : (-1 : ℝ) * ((P 0 - d) / R) =
        (d - P 0) / R := by ring
    rw [hsign]
    constructor
    · intro h
      have hm := (le_div_iff₀ hR).1 h
      rw [hq]
      linarith
    · intro h
      rw [hq] at h
      have hm : R * Real.cos (beta l R) ≤ d - P 0 := by linarith
      exact (le_div_iff₀ hR).2 (by nlinarith [hm])
  have hsweep := signed_circle_cut_sweep d R (-1) (beta l R)
    hR (by norm_num) hbeta0 hbetapi
  rw [hclosed, hcenter', ← hcuts]
  exact hsweep

end BallDensity.Finish
end
