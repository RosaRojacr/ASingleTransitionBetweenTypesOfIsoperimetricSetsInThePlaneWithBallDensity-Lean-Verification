import Mathlib
import BallDensity.Smooth.common_area_regular
import contact.Proof.contact_geometry

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

theorem tips (x y d R : ℝ) (hy : 0 < y) (hr : 0 < R)
    (h1 : x^2 + y^2 = 1) (h2 : (x-d)^2 + y^2 = R^2)
    (h : ∃ u v : Plane, u ≠ v ∧ contacts (d • e1) R = {u,v}) :
    let P : Plane := WithLp.toLp 2 ![x,y]
    let Q : Plane := WithLp.toLp 2 ![x,-y]
    P ≠ Q ∧ contacts (d • e1) R = {P,Q} := by
  intro P Q
  have mem (z : ℝ) (hz : z^2 = y^2) : (WithLp.toLp 2 ![x,z] : Plane) ∈ contacts (d • e1) R := by
    constructor
    · rw [mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.norm_sq_eq]
      simpa [Fin.sum_univ_succ,hz] using h1
    · rw [mem_sphere,dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) hr.le,EuclideanSpace.norm_sq_eq]
      simpa [Fin.sum_univ_succ,e1,hz] using h2
  have hn : P ≠ Q := by
    intro e
    have he := congrArg (fun w : Plane => w 1) e
    simp [P,Q] at he
    linarith
  have hp : P ∈ contacts (d • e1) R := mem y rfl
  have hq : Q ∈ contacts (d • e1) R := mem (-y) (neg_sq y)
  refine ⟨hn,?_⟩
  obtain ⟨u,v,_,e⟩ := h
  rw [e] at hp hq ⊢
  simp only [mem_insert_iff,mem_singleton_iff] at hp hq
  rcases hp with a|a <;> rcases hq with b|b
  · exact (hn (a.trans b.symm)).elim
  · rw [a,b]
  · rw [a,b,Set.pair_comm]
  · exact (hn (a.trans b.symm)).elim

end BallDensity
end
