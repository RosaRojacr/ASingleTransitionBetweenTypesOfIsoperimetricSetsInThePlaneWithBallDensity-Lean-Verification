import Finish.Segments.circularSegment_open_cap_volume

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000



/-- Translating a cap does not change its planar measure. -/
theorem volume_ball_right_cap (c : Plane) (ρ t : ℝ) (hρ : 0 < ρ)
    (ht : t ∈ Set.Icc 0 Real.pi) :
    (volume : Measure Plane) (Metric.ball c ρ ∩
      {x : Plane | c 0 + ρ * Real.cos t ≤ x 0}) =
      ENNReal.ofReal (ρ ^ 2 * seg t) := by
  let f : Plane → Plane := fun x => c + x
  have hf : MeasurePreserving f (volume : Measure Plane) (volume : Measure Plane) :=
    MeasureTheory.measurePreserving_add_left (volume : Measure Plane) c
  let cap : Set Plane := Metric.ball c ρ ∩
    {x : Plane | c 0 + ρ * Real.cos t ≤ x 0}
  have hpre : f ⁻¹' cap = Metric.ball (0 : Plane) ρ ∩
      {x : Plane | ρ * Real.cos t ≤ x 0} := by
    ext x
    simp [f, cap, Metric.mem_ball, dist_eq_norm]
  have hcap : MeasurableSet cap := by
    exact isOpen_ball.measurableSet.inter
      (measurableSet_le continuous_const.measurable (by fun_prop))
  calc
    (volume : Measure Plane) cap =
        (volume : Measure Plane) (f ⁻¹' cap) :=
      (hf.measure_preimage hcap.nullMeasurableSet).symm
    _ = ENNReal.ofReal (ρ ^ 2 * seg t) := by
      rw [hpre]
      exact circularSegment_open_cap_volume ρ t hρ ht

end BallDensity.Finish
end
