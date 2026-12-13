import Mathlib
import BallDensity.ContractCheck
import Next.BHalf.BHalf_Bcircle_cut
import Next.BCuts.Bsin_pi_sub
import Next.CHalf.C_arcAngles
import Next.Shapes.representativeB_iff

noncomputable section
namespace BallDensity.Finish

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- The C boundary arcs are exactly the two signed sweeps; this reuses the
checked closed-half-circle parametrization, including both endpoints. -/
theorem C112_arc_sweeps (R : ℝ) (hR : 0 < R) :
    CinnerArc R = closedSweep (centerC R) R (-1) (angleC R) ∧
    CouterArc R = closedSweep (centerC R) R 1 (Real.pi - angleC R) := by
  exact ⟨CHalf_CinnerArc_eq R hR, CHalf_CouterArc_eq R hR⟩

end BallDensity.Finish
end
