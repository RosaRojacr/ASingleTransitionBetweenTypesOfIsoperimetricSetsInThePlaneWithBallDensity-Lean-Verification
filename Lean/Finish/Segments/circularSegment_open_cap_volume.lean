import Finish.Segments.volume_sphere_zero

noncomputable section
namespace BallDensity.Finish
open Set Real MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Open circular caps have the same measure as the corresponding closed
segment cap; their difference lies on a null circle. -/
theorem circularSegment_open_cap_volume (ρ t : ℝ) (hρ : 0 < ρ)
    (ht : t ∈ Set.Icc 0 Real.pi) :
    (volume : Measure Plane) (Metric.ball (0 : Plane) ρ ∩
      {x : Plane | ρ * Real.cos t ≤ x 0}) =
      ENNReal.ofReal (ρ ^ 2 * seg t) := by
  let closedCap : Set Plane := Metric.closedBall (0 : Plane) ρ ∩
    {x : Plane | ρ * Real.cos t ≤ x 0}
  let openCap : Set Plane := Metric.ball (0 : Plane) ρ ∩
    {x : Plane | ρ * Real.cos t ≤ x 0}
  have hopen : MeasurableSet openCap := by
    exact isOpen_ball.measurableSet.inter
      (measurableSet_le continuous_const.measurable (by fun_prop))
  have hclosed : MeasurableSet closedCap := by
    exact isClosed_closedBall.measurableSet.inter
      (measurableSet_le continuous_const.measurable (by fun_prop))
  have hdiff : closedCap \ openCap ⊆ Metric.sphere (0 : Plane) ρ := by
    intro x hx
    have hle : ‖x‖ ≤ ρ := by
      have := hx.1.1
      simpa [closedCap, Metric.mem_closedBall, dist_zero_right] using this
    have hnot : ρ ≤ ‖x‖ := by
      by_contra h
      have hball : x ∈ Metric.ball (0 : Plane) ρ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_not_ge h
      exact hx.2 ⟨hball, hx.1.2⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact le_antisymm hle hnot
  have hzero : (volume : Measure Plane) (closedCap \ openCap) = 0 :=
    measure_mono_null hdiff (volume_sphere_zero (0 : Plane) ρ)
  have hdisj : Disjoint openCap (closedCap \ openCap) := by
    rw [Set.disjoint_left]
    intro x hx hd
    exact hd.2 hx
  have hdecomp : openCap ∪ (closedCap \ openCap) = closedCap := by
    ext x
    constructor
    · rintro (hx | ⟨hx, _⟩)
      · exact ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
      · exact hx
    · intro hx
      by_cases ho : x ∈ openCap
      · exact Or.inl ho
      · exact Or.inr ⟨hx, ho⟩
  have hmeasure : (volume : Measure Plane) closedCap =
      (volume : Measure Plane) openCap := by
    rw [← hdecomp, measure_union hdisj (hclosed.diff hopen)]
    simp [hzero]
  have harea : (volume : Measure Plane) closedCap =
      ENNReal.ofReal (ρ ^ 2 * seg t) := by
    change (volume : Measure SegmentPlane) (circularSegment ρ t) = _
    exact BallDensity.circularSegment_area ρ t hρ ht
  exact hmeasure.symm.trans harea

end BallDensity.Finish
end
