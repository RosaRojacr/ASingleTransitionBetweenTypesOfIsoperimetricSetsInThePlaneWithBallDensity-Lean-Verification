import BallDensity.Ranges.ray

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


-- C153
theorem area_radius_equiv : ∀ l : ℝ, densityParam l → RayEquiv (areaB l) (l * Real.pi) ∧ RayEquiv (areaC l) 0 ∧ Set.BijOn (areaB l) (Set.Ioi 0) (Set.Ioi (l * Real.pi)) ∧ Set.BijOn (areaC l) (Set.Ioi 0) (Set.Ioi 0) := by
  intro l hl
  obtain ⟨ha, _, hb, _⟩ := endpoint_values l hl
  obtain ⟨_, ma, _, mb⟩ := radius_strictMono l hl
  obtain ⟨ca, _, cb, _, ta, _, tb, _⟩ := maps_unbounded_continuous l hl
  obtain ⟨x,y⟩ := ray _ _ ha ma ca ta
  obtain ⟨z,w⟩ := ray _ _ hb mb cb tb
  exact ⟨x,z,y,w⟩

end BallDensity
end
