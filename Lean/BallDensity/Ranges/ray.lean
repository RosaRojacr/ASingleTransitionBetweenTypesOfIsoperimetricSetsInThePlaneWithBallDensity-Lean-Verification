import BallDensity.Ranges.maps_unbounded_continuous

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


def RayEquiv (f : ℝ → ℝ) (k : ℝ) : Prop := Set.BijOn f (Set.Ici 0) (Set.Ici k) ∧ StrictMonoOn f (Set.Ici 0) ∧ ∃ e : (Set.Ici (0 : ℝ)) ≃ₜ (Set.Ici k), ∀ R : Set.Ici (0 : ℝ), (e R : ℝ) = f (R : ℝ)

theorem ray (f : ℝ → ℝ) (k : ℝ) (he : f 0 = k) (hm : StrictMonoOn f (Ici 0))
    (hc : ContinuousOn f (Ici 0)) (ht : Tendsto f atTop atTop) :
    RayEquiv f k ∧ BijOn f (Ioi 0) (Ioi k) := by
  subst k
  have left_mem_Ici : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  have h : BijOn f (Ici 0) (Ici (f 0)) :=
    ⟨fun r hr => hm.monotoneOn (left_mem_Ici) hr hr, hm.injOn, intermediate_value_Ici hc ht⟩
  have hs : StrictMono (MapsTo.restrict f (Ici 0) (Ici (f 0)) h.mapsTo) :=
    fun x y hxy => hm x.property y.property hxy
  refine ⟨⟨h, hm, (hs.orderIsoOfSurjective _ h.bijective.2).toHomeomorph, fun _ => rfl⟩,
    fun r hr => hm left_mem_Ici (mem_Ici.mpr (le_of_lt hr)) hr, hm.injOn.mono Ioi_subset_Ici_self, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.surjOn (Ioi_subset_Ici_self hy)
  exact ⟨x, (hm.lt_iff_lt left_mem_Ici hx).mp hy, rfl⟩

end BallDensity
end
