import BallDensity.Ranges.endpoint_values

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


def nonnegInv (f : ℝ → ℝ) (x : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ f t = x}

-- C149
theorem growthB : ∀ (l R : ℝ), densityParam l → 0 < R → 2 * l * Real.pi + 2 * seg (angleA l) * R ≤ perimB l R ∧ l * Real.pi + seg (angleA l) * R ^ 2 ≤ areaB l R := by
  intro l R hl hR
  obtain ⟨ha, hp, _⟩ := endpoint_values l hl
  obtain ⟨ca, cp, _⟩ := maps_cont l
  have diff (x : ℝ) (hx : x ∈ Ioo 0 R) := radius_derivatives l x hl hx.1
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope (perimB l) hR cp.continuousOn
    (fun t ht => (diff t ht).1.differentiableAt.differentiableWithinAt)
  have hlo := (perim_deriv_bounds l x hl hx.1).2.2.1
  rw [he, hp, sub_zero] at hlo
  have h1 := (le_div_iff₀ hR).mp hlo
  let f := fun r => areaB l r - seg (angleA l) * r^2
  have hf (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt f (t * deriv (perimB l) t - seg (angleA l) * (2*t)) t := by
    have dr : HasDerivAt (fun r : ℝ => r^2) (2*t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1 <;> norm_num
    exact (diff t ht).2.2.1.sub (dr.const_mul _)
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨y, hy, e⟩ := exists_deriv_eq_slope f hR cf.continuousOn
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
  rw [(hf y hy).deriv, sub_zero] at e
  have h2 := mul_le_mul_of_nonneg_left (perim_deriv_bounds l y hl hy.1).2.2.1 hy.1.le
  have h3 := (le_div_iff₀ hR).mp (show 0 ≤ (f R - f 0) / R by linarith only [h2,e])
  dsimp [f] at h3
  rw [ha] at h3
  constructor <;> linarith

end BallDensity
end
