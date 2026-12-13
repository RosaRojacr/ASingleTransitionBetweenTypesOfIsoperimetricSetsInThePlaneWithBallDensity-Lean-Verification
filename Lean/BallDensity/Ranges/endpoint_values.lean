import BallDensity.Ranges.maps_cont

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


-- C139
theorem endpoint_values : ∀ l : ℝ, densityParam l → areaB l 0 = l*Real.pi ∧ perimB l 0 = 2*l*Real.pi ∧ areaC l 0 = 0 ∧ perimC l 0 = 0 ∧ angleC 0 = Real.pi/2 ∧ ContinuousWithinAt (areaB l) (Ici 0) 0 ∧ ContinuousWithinAt (perimB l) (Ici 0) 0 ∧ ContinuousWithinAt (areaC l) (Ici 0) 0 ∧ ContinuousWithinAt (perimC l) (Ici 0) 0 := by
  intro l hl
  obtain ⟨a,b,c,d⟩ := maps_cont l
  have ha : alpha l 0 = Real.pi := by rw [alpha, (beta_inverse l hl).1]; ring
  have hb : angleC 0 = Real.pi / 2 := by simp [angleC]
  refine ⟨?_, ?_, ?_, ?_, hb, a.continuousWithinAt, b.continuousWithinAt, c.continuousWithinAt, d.continuousWithinAt⟩
  · rw [areaB, ha, seg_pi]; ring
  · rw [perimB, ha]; ring
  · simp [areaC, hb, seg_zero]
  · simp [perimC]

end BallDensity
end
