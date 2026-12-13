import Finish.CircleH1.circlePoint_full_turn_semicircle_cover

noncomputable section
namespace BallDensity.Finish
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


/-- The semicircles overlap exactly at their two common geometric endpoints. -/
theorem circlePoint_semicircle_intersection
    (c : Plane) (r s : ℝ) (hr : 0 < r) (hs : s ^ 2 = 1) :
    (circlePoint c r s '' Set.Icc (-Real.pi) 0) ∩
      (circlePoint c r s '' Set.Icc 0 Real.pi) =
        {circlePoint c r s 0} ∪ {circlePoint c r s Real.pi} := by
  have hperiod := circlePoint_neg_pi_eq_pi c r s
  ext p
  constructor
  · rintro ⟨⟨θ, hθ, rfl⟩, ⟨φ, hφ, hEq⟩⟩
    have hsinEq : Real.sin θ = Real.sin φ := by
      have hc := congrArg (fun z : Plane => z 1) hEq
      simp [circlePoint] at hc
      rcases hc with hc | hr0
      · exact hc.symm
      · exact (hr.ne' hr0).elim
    have hcosProd : s * r * Real.cos θ = s * r * Real.cos φ := by
      have hc := congrArg (fun z : Plane => z 0) hEq
      simp [circlePoint] at hc
      rcases hc with hc | hzero
      · exact congrArg (fun z : ℝ => s * r * z) hc.symm
      · rcases hzero with hs0 | hr0
        · exfalso; nlinarith [hs0, hs]
        · exact (hr.ne' hr0).elim
    have hsne : s ≠ 0 := by nlinarith [hs]
    have hcosEq : Real.cos θ = Real.cos φ :=
      (mul_left_cancel₀ (mul_ne_zero hsne hr.ne')) hcosProd
    have hsinθ : Real.sin θ ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1
    have hsinφ : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
    have hsinθzero : Real.sin θ = 0 := by rw [← hsinEq] at hsinφ; linarith
    have hθends : θ = -Real.pi ∨ θ = 0 := by
      by_cases hθleft : θ = -Real.pi
      · exact Or.inl hθleft
      · right
        apply (Real.sin_eq_zero_iff_of_lt_of_lt
          (lt_of_le_of_ne hθ.1 (Ne.symm hθleft))
          (by linarith [hθ.2, Real.pi_pos])).mp hsinθzero
    have hφends : φ = 0 ∨ φ = Real.pi := by
      by_cases hφright : φ = Real.pi
      · exact Or.inr hφright
      · left
        have hsinφzero : Real.sin φ = 0 := by rw [← hsinEq]; exact hsinθzero
        apply (Real.sin_eq_zero_iff_of_lt_of_lt
          (by linarith [hφ.1, Real.pi_pos])
          (lt_of_le_of_ne hφ.2 hφright)).mp hsinφzero
    rcases hθends with hθleft | hθzero
    · rcases hφends with hφzero | hφright
      · subst θ
        subst φ
        have hfalse : False := by
          norm_num [Real.cos_neg, Real.cos_pi, Real.cos_zero] at hcosEq
        exact hfalse.elim
      · subst θ
        subst φ
        exact Or.inr (by simpa [hperiod])
    · rcases hφends with hφzero | hφright
      · subst θ
        subst φ
        exact Or.inl (by simp)
      · subst θ
        subst φ
        have hfalse : False := by
          norm_num [Real.cos_neg, Real.cos_pi, Real.cos_zero] at hcosEq
        exact hfalse.elim
  · intro hp
    simp only [Set.mem_union, Set.mem_singleton_iff] at hp
    rcases hp with hp0 | hppi
    · subst p
      constructor
      · exact ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩
      · exact ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩
    · subst p
      constructor
      · exact ⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, hperiod⟩
      · exact ⟨Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩

#print axioms circlePoint_full_turn_eq_sphere
#print axioms circlePoint_full_turn_semicircle_cover
#print axioms circlePoint_semicircle_intersection

end BallDensity.Finish
end
