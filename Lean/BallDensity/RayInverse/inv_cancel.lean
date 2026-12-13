import Mathlib
import BallDensity.Ranges.perimeter_radius_equiv
import BallDensity.Gap.sameRadius_gap
import BallDensity.Transport.persistence_of_order

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C155
def RB (l : ℝ) : ℝ → ℝ := nonnegInv (areaB l)

-- C156
def RC (l : ℝ) : ℝ → ℝ := nonnegInv (areaC l)

-- C177
def p0 (l : ℝ) : ℝ := 2*l*Real.pi

-- C178
def rB (l : ℝ) : ℝ → ℝ := nonnegInv (perimB l)

-- C179
def rC (l : ℝ) : ℝ → ℝ := nonnegInv (perimC l)

-- C180
def commonAreaDiff (l p : ℝ) : ℝ := areaB l (rB l p) - areaC l (rC l p)

theorem inv_cancel {f : ℝ → ℝ} {k : ℝ} (h : RayEquiv f k) {r : ℝ} (hr : 0 ≤ r) :
    nonnegInv f (f r) = r := by
  have eq : {t : ℝ | 0 ≤ t ∧ f t = f r} = {r} := by
    ext t
    exact ⟨fun ht => h.1.injOn ht.1 hr ht.2, fun ht => by rw [mem_singleton_iff.mp ht]; exact ⟨hr,rfl⟩⟩
  rw [nonnegInv, eq, csInf_singleton]

end BallDensity
end
