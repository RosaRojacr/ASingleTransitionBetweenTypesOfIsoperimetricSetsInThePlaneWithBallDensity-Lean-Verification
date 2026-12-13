import Finish.BSection.Bchord_sections

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 2000000



/-- The B unit-circle arc is the left signed half-plane cut. -/
theorem BunitArc_halfplane (l R : ℝ) (hl : densityParam l) (hR : 0 < R) :
    BunitArc l R =
      Metric.sphere (0 : Plane) 1 ∩ {x : Plane | x 0 ≤ chordX l R} := by
  have hq := (Bchord_sections l R hl hR).1
  have hbetaRange : beta l R ∈ Set.Ioc 0 (Real.pi - angleA l) :=
    ((beta_inverse l hl).2.1 R hR.le).2.1
  have ha := (angle_constants l hl).1
  have hα0 : 0 ≤ alpha l R := by
    unfold alpha
    linarith [hbetaRange.1]
  have hαπ : alpha l R ≤ Real.pi := by
    unfold alpha
    linarith [hbetaRange.2]
  have hcuts :
      {x : Plane | Real.cos (alpha l R) ≤
          (-1 : ℝ) * ((x 0 - 0) / 1)} =
        {x : Plane | x 0 ≤ chordX l R} := by
    ext x
    simp only [Set.mem_setOf_eq]
    have hsign : (-1 : ℝ) * ((x 0 - 0) / 1) = -x 0 := by ring
    rw [hsign]
    constructor <;> intro h <;> nlinarith [hq]
  have hsweep := signed_circle_cut_sweep 0 1 (-1) (alpha l R)
    (by norm_num) (by norm_num) hα0 hαπ
  calc
    BunitArc l R = closedSweep 0 1 (-1) (alpha l R) :=
      BunitArc_sweep l R hl hR
    _ = Metric.sphere (0 : Plane) 1 ∩
        {x : Plane | Real.cos (alpha l R) ≤
          (-1 : ℝ) * ((x 0 - 0) / 1)} := by simpa using hsweep.symm
    _ = Metric.sphere (0 : Plane) 1 ∩
        {x : Plane | x 0 ≤ chordX l R} := by rw [hcuts]

end BallDensity.Finish
end
