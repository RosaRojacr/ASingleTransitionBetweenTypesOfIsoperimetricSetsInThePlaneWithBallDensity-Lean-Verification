import Mathlib
import BallDensity.ContractCheck
import Next.ArcCut.frontier_repC_eq_arcs
import Next.Sweeps.Ctip_mem_unitSweep

noncomputable section
namespace BallDensity

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- Both B contact tips lie on each of the three relevant closed/open arc pieces. -/
theorem Btip_mem_B_arcs (l R ε : ℝ) (hl : densityParam l) (hR : 0 < R)
    (hε : ε = 1 ∨ ε = -1) :
    Btip l R ε ∈ BunitArc l R ∧
      Btip l R ε ∈ BouterArc l R ∧
      Btip l R ε ∈ BinnerArc l R := by
  have hcontacts := (B_two_intersections l R hl hR).2.2.2
  have hcontact :
      Btip l R ε ∈ Metric.sphere (0 : Plane) 1 ∩
        Metric.sphere (centerB l R) R := by
    rw [hcontacts]
    rcases hε with hε | hε
    · subst ε
      simp
    · subst ε
      simp
  have hunit : Btip l R ε ∈ Metric.sphere (0 : Plane) 1 := hcontact.1
  have hcenter : Btip l R ε ∈ Metric.sphere (centerB l R) R := hcontact.2
  have hcenterNorm : ‖Btip l R ε - centerB l R‖ = R := by
    simpa [Metric.mem_sphere] using hcenter
  have hunitdist : dist (Btip l R ε) (0 : Plane) = 1 := by
    simpa [dist_comm, Metric.mem_sphere] using hunit
  constructor
  · change Btip l R ε ∈ Metric.sphere 0 1 \ Metric.ball (centerB l R) R
    refine ⟨hunit, ?_⟩
    intro hball
    have hlt : ‖Btip l R ε - centerB l R‖ < R := by
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp hball)
    rw [hcenterNorm] at hlt
    exact (lt_irrefl R hlt)
  constructor
  · change Btip l R ε ∈ Metric.sphere (centerB l R) R \ unitDisk
    refine ⟨hcenter, ?_⟩
    intro hball
    have hlt : dist (Btip l R ε) (0 : Plane) < 1 := by
      simpa [unitDisk, Metric.mem_ball] using hball
    rw [hunitdist] at hlt
    exact (lt_irrefl 1 hlt)
  · change Btip l R ε ∈
      Metric.sphere (centerB l R) R ∩ Metric.closedBall (0 : Plane) 1
    refine ⟨hcenter, ?_⟩
    exact Metric.mem_closedBall.mpr (by rw [hunitdist])

end BallDensity
end
