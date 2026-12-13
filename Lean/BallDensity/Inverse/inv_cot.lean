import BallDensity.Inverse.cot_inv

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


theorem inv_cot (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi) :
    angleC (Real.cos t / Real.sin t) = t := by
  rw [cot_eq, angleC, Real.arctan_tan (by linarith) (by linarith)]; ring

end BallDensity
end
