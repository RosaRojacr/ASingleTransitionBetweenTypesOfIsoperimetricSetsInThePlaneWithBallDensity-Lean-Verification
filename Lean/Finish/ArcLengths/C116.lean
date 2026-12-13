import Mathlib
import BallDensity.ContractCheck
import Finish.BGeom.C099
import Next.CHalf.C_arcAngles
import Finish.CircleH1Exact.closedSweep_h1_exact_le_pi

noncomputable section
namespace BallDensity.Finish

open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval

set_option maxHeartbeats 2000000

/-- Exact C116 B-arc lengths, including the reflex outer sweep. -/
theorem C116 : ContractCheck.targetC116 := by
  intro l R hl hR
  have hbetaRange : beta l R ∈ Set.Ioc 0 (Real.pi - angleA l) :=
    ((beta_inverse l hl).2.1 R hR.le).2.1
  have ha := (angle_constants l hl).1
  have hα0 : 0 ≤ alpha l R := by
    unfold alpha
    linarith [hbetaRange.1]
  have hαπ : alpha l R ≤ Real.pi := by
    unfold alpha
    linarith [hbetaRange.2]
  have houter0 : 0 ≤ Real.pi - beta l R := by
    linarith [hbetaRange.2, ha]
  have houterπ : Real.pi - beta l R ≤ Real.pi := by
    linarith [hbetaRange.1]
  constructor
  · rw [BunitArc_sweep l R hl hR]
    simpa using
      (closedSweep_h1_exact_le_pi 0 1 (-1) (alpha l R) one_pos (by norm_num)
        hα0 hαπ)
  · rw [BouterArc_sweep l R hl hR]
    exact closedSweep_h1_exact_le_pi (centerB l R) R 1 (Real.pi - beta l R)
      hR (by norm_num) houter0 houterπ

end BallDensity.Finish
end
