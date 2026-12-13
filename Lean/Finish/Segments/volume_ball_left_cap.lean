import Finish.Segments.volume_ball_right_cap

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Reflection and translation reduce a left cap to the right-cap formula. -/
theorem volume_ball_left_cap (c : Plane) (ρ t : ℝ) (hρ : 0 < ρ)
    (ht : t ∈ Set.Icc 0 Real.pi) :
    (volume : Measure Plane) (Metric.ball c ρ ∩
      {x : Plane | x 0 ≤ c 0 - ρ * Real.cos t}) =
      ENNReal.ofReal (ρ ^ 2 * seg t) := by
  let f : Plane → Plane := fun x => c + -x
  have hneg : MeasurePreserving (fun x : Plane => -x)
      (volume : Measure Plane) (volume : Measure Plane) :=
    LinearIsometryEquiv.measurePreserving (LinearIsometryEquiv.neg ℝ (E := Plane))
  have htrans : MeasurePreserving (fun x : Plane => c + x)
      (volume : Measure Plane) (volume : Measure Plane) :=
    MeasureTheory.measurePreserving_add_left (volume : Measure Plane) c
  have hf : MeasurePreserving f (volume : Measure Plane) (volume : Measure Plane) := by
    exact htrans.comp hneg
  let cap : Set Plane := Metric.ball c ρ ∩
    {x : Plane | x 0 ≤ c 0 - ρ * Real.cos t}
  have hpre : f ⁻¹' cap = Metric.ball (0 : Plane) ρ ∩
      {x : Plane | ρ * Real.cos t ≤ x 0} := by
    ext x
    simp [f, cap, Metric.mem_ball, dist_eq_norm]
    intro _
    constructor <;> intro h <;> linarith
  have hcap : MeasurableSet cap := by
    exact isOpen_ball.measurableSet.inter
      (measurableSet_le (by fun_prop) continuous_const.measurable)
  calc
    (volume : Measure Plane) cap =
        (volume : Measure Plane) (f ⁻¹' cap) :=
      (hf.measure_preimage hcap.nullMeasurableSet).symm
    _ = ENNReal.ofReal (ρ ^ 2 * seg t) := by
      rw [hpre]
      exact circularSegment_open_cap_volume ρ t hρ ht

end BallDensity.Finish
end
