import Mathlib
import BallDensity.ContractCheck
import Next.ArcCut.frontier_repC_eq_arcs
import Next.Sweeps.Ctip_mem_unitSweep
import BallDensity.Order.lemma_four_of_realization
import BallDensity.Tips.C_orthogonal

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


theorem C_tip_angle (R : ℝ) (hR : 0 < R) :
    InnerProductGeometry.angle (Ctip R 1) (Ctip R (-1)) =
      Real.pi - 2 * angleC R := by
  rcases Ctip_circlePoint R with ⟨hp, hq⟩
  rw [hp, hq]
  unfold InnerProductGeometry.angle circlePoint angleC
  simp [PiLp.inner_apply, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  have htrig : Real.cos (Real.arctan R) * Real.cos (Real.arctan R) -
      Real.sin (Real.arctan R) * Real.sin (Real.arctan R) =
        Real.cos (2 * Real.arctan R) := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.arctan R)]
  rw [show Real.cos (Real.arctan R) * Real.cos (Real.arctan R) +
      -(Real.sin (Real.arctan R) * Real.sin (Real.arctan R)) =
        Real.cos (Real.arctan R) * Real.cos (Real.arctan R) -
          Real.sin (Real.arctan R) * Real.sin (Real.arctan R) by ring, htrig]
  have hrange : 2 * Real.arctan R ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · nlinarith [Real.arctan_lt_pi_div_two R]
  rw [Real.arccos_cos hrange.1 hrange.2]
  ring

end BallDensity

#print axioms BallDensity.C_tip_angle

end
