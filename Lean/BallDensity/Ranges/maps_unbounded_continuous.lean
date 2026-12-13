import BallDensity.Ranges.growthB

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


-- C151
theorem maps_unbounded_continuous : ∀ l : ℝ, densityParam l → ContinuousOn (areaB l) (Set.Ici 0) ∧ ContinuousOn (perimB l) (Set.Ici 0) ∧ ContinuousOn (areaC l) (Set.Ici 0) ∧ ContinuousOn (perimC l) (Set.Ici 0) ∧ Tendsto (areaB l) atTop atTop ∧ Tendsto (perimB l) atTop atTop ∧ Tendsto (areaC l) atTop atTop ∧ Tendsto (perimC l) atTop atTop := by
  intro l hl
  obtain ⟨a,b,c,d⟩ := maps_cont l
  have hs := (perim_deriv_bounds l 1 hl one_pos).1
  have hπ := Real.pi_pos
  have hl0 := hl.1
  have sq : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by decide)
  refine ⟨a.continuousOn, b.continuousOn, c.continuousOn, d.continuousOn, ?_, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left _ (l*Real.pi) (sq.const_mul_atTop hs))
    filter_upwards [eventually_gt_atTop 0] with r hr using (growthB l r hl hr).2
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left _ (2*l*Real.pi) (tendsto_id.const_mul_atTop (mul_pos two_pos hs)))
    filter_upwards [eventually_gt_atTop 0] with r hr using (growthB l r hl hr).1
  · have hm : 0 < Real.pi*(1+l) := by positivity
    refine tendsto_atTop_mono' atTop ?_ ((sq.const_mul_atTop hm).atTop_div_const two_pos)
    filter_upwards [eventually_gt_atTop 0] with r hr using (growthC l r hl hr).2.2.1.le
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (show 0 < Real.pi*(1+l) by positivity))
    filter_upwards [eventually_gt_atTop 0] with r hr using (growthC l r hl hr).1.le

end BallDensity
end
