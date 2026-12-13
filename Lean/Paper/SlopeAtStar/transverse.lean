import Paper.SlopeAtStar.radiiAtStar

noncomputable section
namespace BallDensity.Paper


/-- The explicit B profile minus C has strictly positive slope at the crossing. -/
theorem transverse : Transverse := by
  intro l hl
  obtain ⟨hv, _, hb, hbc⟩ := scalar_crossing l hl
  obtain ⟨hbEq, hcEq⟩ := radiiAtStar l hl
  have hbPos : 0 < RB l (transitionArea l) := hbEq ▸ hb
  have hlt : RB l (transitionArea l) < RC l (transitionArea l) := hbEq ▸ hcEq ▸ hbc
  obtain ⟨hB, hC⟩ := slopes l (transitionArea l) hl hv
  have hd : HasDerivAt (fun v => B l v - C l v)
      (1 / RB l (transitionArea l) - 1 / RC l (transitionArea l)) (transitionArea l) :=
    HasDerivAt.sub hB hC
  refine ⟨hd, ?_⟩
  rw [HasDerivAt.deriv hd]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt hbPos hlt)

end BallDensity.Paper
end
