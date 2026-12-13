import Finish.CircleH1Exact.circlePoint_sphere_h1_exact

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval
set_option linter.style.haveILetI false


/-- Exact H1 length of a signed closed sweep up to and including a
semicircle; at the endpoint it is the full circle. -/
theorem closedSweep_h1_exact_le_pi
    (c : Plane) (r s t : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1)
    (ht : 0 ≤ t) (htπ : t ≤ Real.pi) :
    H1 (closedSweep c r s t) = ENNReal.ofReal (2 * r * t) := by
  by_cases hlt : t < Real.pi
  · exact closedSweep_h1_exact c r s t hr hs ht hlt
  · have htEq : t = Real.pi := le_antisymm htπ (not_lt.mp hlt)
    rw [htEq, closedSweep_eq_circlePoint_image, circlePoint_full_turn_eq_sphere c r s hr hs]
    exact circlePoint_sphere_h1_exact c r s hr hs

#print axioms circlePoint_semicircle_h1_exact
#print axioms circlePoint_sphere_h1_exact
#print axioms closedSweep_h1_exact_le_pi
#check circlePoint_semicircle_h1_exact
#check circlePoint_sphere_h1_exact
#check closedSweep_h1_exact_le_pi

end BallDensity.Finish

end
