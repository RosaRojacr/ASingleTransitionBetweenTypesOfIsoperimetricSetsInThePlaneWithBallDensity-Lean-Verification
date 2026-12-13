import Mathlib
import BallDensity.Order.lemma_four_of_realization

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

attribute [local fun_prop] Real.contDiff_arctan

theorem smoothInv {f : ℝ → ℝ} {k : ℝ} (h : RayEquiv f k) (h0 : f 0 = k)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x > 0, 0 < deriv f x) :
    ContDiffOn ℝ ∞ (nonnegInv f) (Ioi k) := by
  let g := nonnegInv f
  have eq (y : ℝ) (hy : k < y) : 0 < g y ∧ f (g y) = y := by
    obtain ⟨x,hx,rfl⟩ := h.1.surjOn (mem_Ici.mpr hy.le)
    have e : {t : ℝ | 0 ≤ t ∧ f t = f x} = {x} := by
      ext t
      exact ⟨fun ht => h.1.injOn ht.1 hx ht.2,fun ht => by rw [mem_singleton_iff.mp ht]; exact ⟨hx,rfl⟩⟩
    unfold g nonnegInv
    rw [e,csInf_singleton]
    exact ⟨(h.2.1.lt_iff_lt (mem_Ici.mpr le_rfl) hx).mp (h0.trans_lt hy),rfl⟩
  have hc : ContinuousOn g (Ioi k) := by
    obtain ⟨e,he⟩ := h.2.2
    rw [continuousOn_iff_continuous_domRestrict]
    let inc : Ioi k → Ici k := fun x => ⟨x.val,Ioi_subset_Ici_self x.property⟩
    have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
    have heq : (Ioi k).domRestrict g = fun y => (e.symm (inc y) : ℝ) := by
      funext y
      have ht := he (e.symm (inc y))
      rw [e.apply_symm_apply] at ht
      exact h.1.injOn (eq y y.property).1.le (e.symm (inc y)).property ((eq y y.property).2.trans ht)
    rw [heq]
    exact continuous_subtype_val.comp (e.symm.continuous.comp hinc)
  have hd (y : ℝ) (hy : y ∈ Ioi k) : HasDerivAt g (deriv f (g y))⁻¹ y := by
    apply HasDerivAt.of_local_left_inverse (hc.continuousAt (isOpen_Ioi.mem_nhds hy))
      (hf.contDiffAt.hasStrictDerivAt (by simp)).hasDerivAt (hp _ (eq y hy).1).ne'
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz using (eq z hz).2
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have d : ContDiff ℝ (n : ℕ∞ω) (deriv f) :=
      contDiffOn_univ.mp (hf.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
    exact ((d.comp_contDiffOn ih).inv (fun y hy => (hp _ (eq y hy).1).ne')).congr
      (fun y hy => (hd y hy).deriv)

end BallDensity
end
