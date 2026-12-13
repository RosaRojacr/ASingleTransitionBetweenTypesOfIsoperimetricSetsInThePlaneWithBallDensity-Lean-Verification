import BallDensity.Consequences.cmv_C_formula_change

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C227
theorem unit_disk_rigidity : ∀ c : Plane, Metric.ball c 1 ⊆ unitDisk → c = 0 ∧ Metric.ball c 1 = unitDisk := by
  intro c h
  suffices c = 0 from ⟨this,by rw [this]; rfl⟩
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have hu : ‖c‖ < 1 := by simpa [unitDisk,mem_ball] using h (mem_ball_self one_pos)
  let x := ‖c‖⁻¹ • c
  have hx : ‖x‖ = 1 := by simp [x,norm_smul,hp.ne']
  have he : x-c = (1-‖c‖) • x := by rw [sub_smul,one_smul]; simp [x,smul_smul,hp.ne']
  have hm : x ∈ ball c 1 := by
    rw [mem_ball,dist_eq_norm,he,norm_smul,hx,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr hu.le)]
    linarith
  have ht := h hm
  rw [unitDisk,mem_ball,dist_zero_right,hx] at ht
  exact lt_irrefl _ ht

end BallDensity

end
