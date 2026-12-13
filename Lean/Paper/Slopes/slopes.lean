import Paper.Slopes.profileSlope

noncomputable section
namespace BallDensity.Paper
open Set Filter
open scoped ContDiff Topology


/-- The slopes of the explicit B and C profiles, above the B area endpoint. -/
theorem slopes : Slopes := by
  intro l v hl hv
  have hvC : 0 < v := (mul_pos hl.1 Real.pi_pos).trans hv
  obtain ⟨bSmooth, cSmooth⟩ := area_inverse_smooth l hl
  obtain ⟨bInv, cInv, _, _, bPos, cPos⟩ := ContractCheck.C157 l hl
  have hb := bPos v hv
  have hc := cPos v hvC
  obtain ⟨hbP, _, hbA, _⟩ := ContractCheck.C145 l (RB l v) hl hb
  obtain ⟨_, hcP, _, hcA⟩ := ContractCheck.C145 l (RC l v) hl hc
  change HasDerivAt (perimB l ∘ RB l) (1 / RB l v) v ∧
    HasDerivAt (perimC l ∘ RC l) (1 / RC l v) v
  exact ⟨profileSlope hv bSmooth (fun w hw => (bInv w hw.le).2) hb hbP hbA,
    profileSlope hvC cSmooth (fun w hw => (cInv w hw.le).2) hc hcP hcA⟩

#print axioms slopes
end BallDensity.Paper

end
