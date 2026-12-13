import Paper.Small.diskPerimeterFormula

namespace BallDensity.Paper


/-- Any contained disk at the prescribed radius realizes the Type A value. -/
theorem diskRealization : ArcGeometry → ∀ (l v : ℝ), densityParam l → 0 < v →
    ∀ c : Plane, Metric.ball c (Real.sqrt (v / (l * Real.pi))) ⊆ unitDisk →
    let E := Metric.ball c (Real.sqrt (v / (l * Real.pi)))
    familyA E ∧ admissible E ∧ weightedArea l E = v ∧
      weightedPerimeter l E = 2 * Real.sqrt (Real.pi * l * v) := by
  intro g l v hl hv c hsub
  have hcoeff := mul_pos hl.1 Real.pi_pos
  have hratio := div_pos hv hcoeff
  have hr := Iff.mpr Real.sqrt_pos hratio
  obtain ⟨_, hadm, harea, hperim⟩ := g.disk l c _ hl hr hsub
  have hscale : l * Real.pi * Real.sqrt (v / (l * Real.pi)) ^ 2 = v := by
    rw [Real.sq_sqrt hratio.le, mul_div_cancel₀ _ hcoeff.ne']
  refine ⟨⟨c, _, hr, rfl, hsub⟩, hadm, harea.trans hscale, ?_⟩
  rw [hperim, diskPerimeterFormula l _ hl.1 hr.le, hscale]

end BallDensity.Paper
