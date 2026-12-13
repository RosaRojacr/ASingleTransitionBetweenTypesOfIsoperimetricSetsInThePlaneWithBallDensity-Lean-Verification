import Paper.Scope.explicitPersistence

noncomputable section
namespace BallDensity.Paper
open Set Filter
open scoped ContDiff Topology

theorem profileSlope {A P R : ℝ → ℝ} {a v p : ℝ}
    (hv : a < v) (hR : ContDiffOn ℝ ∞ R (Ioi a))
    (hinv : ∀ w, a < w → A (R w) = w) (hr : 0 < R v)
    (hP : HasDerivAt P p (R v))
    (hA : HasDerivAt A (R v * deriv P (R v)) (R v)) :
    HasDerivAt (P ∘ R) (1 / R v) v := by
  have hnear := IsOpen.mem_nhds isOpen_Ioi (show v ∈ Ioi a from hv)
  have hs := ContDiffWithinAt.contDiffAt (hR v hv) hnear
  have hRd := DifferentiableAt.hasDerivAt (ContDiffAt.differentiableAt hs (by simp))
  have heq : A ∘ R =ᶠ[𝓝 v] id := by
    filter_upwards [hnear] with w hw using hinv w hw
  -- Differentiate the inverse identity on a neighborhood of v.
  have harea : HasDerivAt id ((R v * deriv P (R v)) * deriv R v) v :=
    HasDerivAt.congr_of_eventuallyEq (HasDerivAt.comp v hA hRd) heq.symm
  have hone := HasDerivAt.unique harea (hasDerivAt_id v)
  have hcoeff : p * deriv R v = 1 / R v := (eq_div_iff_mul_eq hr.ne').2 (by
    rw [mul_comm (p * deriv R v), ← mul_assoc, ← hP.deriv]
    exact hone)
  rw [← hcoeff]
  exact HasDerivAt.comp v hP hRd

end BallDensity.Paper
end
