import BallDensity.Monotone.radius_partial_pos

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


-- C147
theorem radius_strictMono : ∀ l : ℝ, densityParam l → StrictMonoOn (perimB l) (Set.Ici 0) ∧ StrictMonoOn (areaB l) (Set.Ici 0) ∧ StrictMonoOn (perimC l) (Set.Ici 0) ∧ StrictMonoOn (areaC l) (Set.Ici 0) := by
  intro l hl
  have cont : Continuous (beta l) := by unfold beta; fun_prop
  have cont' : Continuous angleC := by unfold angleC; fun_prop
  have cs : Continuous seg := by unfold seg; fun_prop
  have ca : Continuous (alpha l) := cont.add continuous_const
  have pos (R : ℝ) (hr : R ∈ interior (Ici (0 : ℝ))) :
      0 < deriv (perimB l) R ∧ 0 < deriv (areaB l) R ∧
      0 < deriv (perimC l) R ∧ 0 < deriv (areaC l) R := by
    rw [interior_Ici] at hr
    obtain ⟨hp, _, hb, _, _, hc, _⟩ := perim_deriv_bounds l R hl hr
    obtain ⟨hu, hv⟩ := radius_partial_pos l R hl hr
    exact ⟨by linarith, hu, lt_trans (mul_pos Real.pi_pos (add_pos one_pos hl.1)) hc, hv⟩
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ (fun R h => (pos R h).1),
    strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ (fun R h => (pos R h).2.1),
    strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ (fun R h => (pos R h).2.2.1),
    strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ (fun R h => (pos R h).2.2.2)⟩
  all_goals apply Continuous.continuousOn
  · unfold perimB; fun_prop
  · unfold areaB; fun_prop
  · unfold perimC; fun_prop
  · unfold areaC; fun_prop

end BallDensity

end
