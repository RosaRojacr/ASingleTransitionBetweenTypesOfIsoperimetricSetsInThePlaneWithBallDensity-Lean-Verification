import BallDensity.Rotation.rot_inv

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


def rotIso (t : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := rot t
  invFun := rot (-t)
  left_inv := rot_inv t
  right_inv x := by simpa using rot_inv (-t) x
  map_add' x y := by ext i; fin_cases i <;> simp [rot,e1] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [rot,e1] <;> ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ,rot,e1]
    linear_combination ((x 0)^2 + (x 1)^2) * Real.sin_sq_add_cos_sq t

-- C051
theorem rotation_geometric : ∀ (t : ℝ) (E : Set Plane), Isometry (rot t) ∧ (∀ x : Plane, rot (-t) (rot t x) = x) ∧ (volume : Measure Plane) (rot t '' E) = volume E ∧ H1 (rot t '' E) = H1 E := by
  intro t E
  let e := rotIso t
  refine ⟨e.isometry,rot_inv t,?_,e.isometry.hausdorffMeasure_image (Or.inl zero_le_one) E⟩
  have me := e.symm.toHomeomorph.measurableEmbedding
  have h := e.symm.measurePreserving.measure_preimage_emb me E
  rw [show rot t '' E = e.symm ⁻¹' E by
    ext x
    change x ∈ e '' E ↔ e.symm x ∈ E
    exact ⟨by rintro ⟨y,hy,rfl⟩;simpa,fun hx => ⟨_,hx,e.apply_symm_apply x⟩⟩]
  exact h

end BallDensity

end
