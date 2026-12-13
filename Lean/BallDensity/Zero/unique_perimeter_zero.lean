import BallDensity.Zero.G_tendsto_atBot

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C203
theorem unique_perimeter_zero : ∀ l : ℝ, densityParam l → (∃! p : ℝ, p0 l < p ∧ commonAreaDiff l p = 0) ∧ p0 l < pZero l ∧ commonAreaDiff l (pZero l) = 0 ∧ (∀ p ∈ Ico (p0 l) (pZero l), 0 < commonAreaDiff l p) ∧ (∀ p ∈ Ioi (pZero l), commonAreaDiff l p < 0) := by
  intro l hl
  obtain ⟨_,anti,hu⟩ := crossing_data l hl
  refine ⟨hu,?_⟩
  obtain ⟨p,⟨hp,hz⟩,uniq⟩ := hu
  have he : pZero l = p := by
    unfold pZero
    have eq : {q : ℝ | p0 l < q ∧ commonAreaDiff l q = 0} = {p} := by
      ext q
      exact ⟨fun h => uniq q h,fun h => by rw [mem_singleton_iff.mp h]; exact ⟨hp,hz⟩⟩
    rw [eq, csInf_singleton]
  rw [he]
  exact ⟨hp,hz,fun q h => hz ▸ anti h.1 hp.le h.2,
    fun q h => (anti hp.le (mem_Ici.mpr (hp.trans h).le) h).trans_eq hz⟩

end BallDensity
end
