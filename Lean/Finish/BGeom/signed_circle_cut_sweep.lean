import Mathlib
import BallDensity.ContractCheck
import Finish.BArcChord.C099_frontier
import Next.BHalf.BHalf_Bcircle_cut
import Next.BCuts.Bsin_pi_sub
import Next.CHalf.C_arcAngles
import Next.Shapes.representativeB_iff

noncomputable section
namespace BallDensity.Finish

open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

set_option maxHeartbeats 2000000

/-- A signed cosine cut on a circle centered on the positive first axis is
exactly its closed angular sweep. -/
theorem signed_circle_cut_sweep (d r ε t : ℝ)
    (hr : 0 < r) (hε : ε ^ 2 = 1)
    (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    Metric.sphere (d • e1) r ∩
      {P : Plane | Real.cos t ≤ ε * ((P 0 - d) / r)} =
      closedSweep (d • e1) r ε t := by
  have hc0 : (d • e1 : Plane) 0 = d := by simp [e1]
  have hc1 : (d • e1 : Plane) 1 = 0 := by simp [e1]
  ext P
  change P ∈ Metric.sphere (d • e1) r ∩
      {P : Plane | Real.cos t ≤ ε * ((P 0 - d) / r)} ↔
    P ∈ closedSweep (d • e1) r ε t
  rw [closedSweep, Set.mem_image]
  constructor
  · rintro ⟨hsphere, hcut⟩
    have hdist : ‖P - d • e1‖ = r := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hsphere
    have hcoord : (P 0 - d) ^ 2 + (P 1) ^ 2 = r ^ 2 := by
      have hsq := congrArg (fun z : ℝ => z ^ 2) hdist
      rw [BHalf_norm_sq (P - d • e1)] at hsq
      have h0 : (P - d • e1) 0 = P 0 - d := by simp [hc0]
      have h1 : (P - d • e1) 1 = P 1 := by simp [hc1]
      rw [h0, h1] at hsq
      exact hsq
    let x : ℝ := ε * ((P 0 - d) / r)
    let y : ℝ := P 1 / r
    have hcircle : x ^ 2 + y ^ 2 = 1 := by
      dsimp [x, y]
      field_simp [hr.ne']
      nlinarith [hcoord, hε]
    have hcut' : Real.cos t ≤ x := by simpa [x] using hcut
    obtain ⟨θ, hθ, hcos, hsin⟩ :=
      (CHalf_signedTrigArc_iff t x y ht0 htπ hcircle).2 hcut'
    have hP0 : P 0 = d + ε * r * Real.cos θ := by
      have hratio : ε * r * Real.cos θ = P 0 - d := by
        rw [hcos]
        dsimp [x]
        field_simp [hr.ne']
        rw [hε]
        <;> ring
      calc
        P 0 = d + (P 0 - d) := by ring
        _ = d + ε * r * Real.cos θ := by rw [← hratio]
    have hP1 : P 1 = r * Real.sin θ := by
      rw [hsin]
      dsimp [y]
      field_simp [hr.ne']
      <;> ring
    refine ⟨θ, hθ, ?_⟩
    ext i
    fin_cases i <;> simp [circlePoint, hc0, hc1, hP0, hP1]
  · rintro ⟨θ, hθ, hP⟩
    have hP0 : P 0 = d + ε * r * Real.cos θ := by
      have h := congrArg (fun z : Plane => z 0) hP
      simpa [circlePoint, hc0] using h.symm
    have hP1 : P 1 = r * Real.sin θ := by
      have h := congrArg (fun z : Plane => z 1) hP
      simpa [circlePoint, hc1] using h.symm
    have hdistSq : ‖P - d • e1‖ ^ 2 = r ^ 2 := by
      rw [BHalf_norm_sq (P - d • e1)]
      have h0 : (P - d • e1) 0 = P 0 - d := by simp [hc0]
      have h1 : (P - d • e1) 1 = P 1 := by simp [hc1]
      rw [h0, h1, hP0, hP1]
      have heps : (ε * r * Real.cos θ) ^ 2 = (r * Real.cos θ) ^ 2 := by
        calc
          (ε * r * Real.cos θ) ^ 2 = ε ^ 2 * (r * Real.cos θ) ^ 2 := by ring
          _ = (r * Real.cos θ) ^ 2 := by rw [hε]; ring
      nlinarith [Real.sin_sq_add_cos_sq θ, heps]
    have hdist : ‖P - d • e1‖ = r := by
      nlinarith [norm_nonneg (P - d • e1), hdistSq, hr]
    have hsphere : P ∈ Metric.sphere (d • e1) r := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hdist
    have hcosbound : Real.cos t ≤ Real.cos θ :=
      cos_ge_of_mem_signed_interval ht0 htπ hθ
    have hcut : Real.cos t ≤ ε * ((P 0 - d) / r) := by
      have hratio : ε * ((P 0 - d) / r) = Real.cos θ := by
        rw [hP0]
        calc
          ε * ((d + ε * r * Real.cos θ - d) / r) =
              ε ^ 2 * Real.cos θ := by field_simp [hr.ne']; ring
          _ = Real.cos θ := by rw [hε]; ring
      rw [hratio]
      exact hcosbound
    exact ⟨hsphere, hcut⟩

end BallDensity.Finish
end
