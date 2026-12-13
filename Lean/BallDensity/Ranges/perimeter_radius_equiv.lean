import BallDensity.Ranges.area_radius_equiv

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


-- C154
theorem perimeter_radius_equiv : ∀ l : ℝ, densityParam l → RayEquiv (perimB l) (2 * l * Real.pi) ∧ RayEquiv (perimC l) 0 ∧ Set.BijOn (perimB l) (Set.Ioi 0) (Set.Ioi (2 * l * Real.pi)) ∧ Set.BijOn (perimC l) (Set.Ioi 0) (Set.Ioi 0) := by
  intro l hl
  obtain ⟨_, ha, _, hb, _⟩ := endpoint_values l hl
  obtain ⟨ma, _, mb, _⟩ := radius_strictMono l hl
  obtain ⟨_, ca, _, cb, _, ta, _, tb⟩ := maps_unbounded_continuous l hl
  obtain ⟨x,y⟩ := ray _ _ ha ma ca ta
  obtain ⟨z,w⟩ := ray _ _ hb mb cb tb
  exact ⟨x,z,y,w⟩

end BallDensity

end
