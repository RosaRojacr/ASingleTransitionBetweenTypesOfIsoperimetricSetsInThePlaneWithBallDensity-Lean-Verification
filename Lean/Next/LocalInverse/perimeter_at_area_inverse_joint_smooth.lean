import Next.LocalInverse.Check02

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000


/-- Joint smoothness of the two perimeters evaluated at their canonical area
inverse radii, with the positivity transport needed to apply C213. -/
theorem perimeter_at_area_inverse_joint_smooth :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => perimB z.1 (RB z.1 z.2)) {z | U z} ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => perimC z.1 (RC z.1 z.2)) {z | Upos z} := by
  have h215 : ContractCheck.targetC215 := areaInverse_joint_smooth
  rcases h215 with ⟨hRB, hRC⟩
  have hperimB := ContractCheck.C213 perimB (by simp)
  have hpairB : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (z.1, RB z.1 z.2)) {z | U z} := by
    change ContDiffOn ℝ ∞
      (fun z : ℝ × ℝ => (Prod.fst z, Function.uncurry RB z)) {z | U z}
    exact contDiffOn_fst.prodMk hRB
  have hmapB : Set.MapsTo (fun z : ℝ × ℝ => (z.1, RB z.1 z.2))
      {z | U z} {q | Upos q} := by
    intro z hz
    have hr : 0 < RB z.1 z.2 :=
      (ContractCheck.C157 z.1 hz.1).2.2.2.2.1 z.2 hz.2
    exact ⟨hz.1, hr⟩
  have hcompB := hperimB.comp hpairB hmapB
  have hperimC := ContractCheck.C213 perimC (by simp)
  have hpairC : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (z.1, RC z.1 z.2)) {z | Upos z} := by
    change ContDiffOn ℝ ∞
      (fun z : ℝ × ℝ => (Prod.fst z, Function.uncurry RC z)) {z | Upos z}
    exact contDiffOn_fst.prodMk hRC
  have hmapC : Set.MapsTo (fun z : ℝ × ℝ => (z.1, RC z.1 z.2))
      {z | Upos z} {q | Upos q} := by
    intro z hz
    have hr : 0 < RC z.1 z.2 :=
      (ContractCheck.C157 z.1 hz.1).2.2.2.2.2 z.2 hz.2
    exact ⟨hz.1, hr⟩
  have hcompC := hperimC.comp hpairC hmapC
  constructor
  · simpa [Function.comp_def] using hcompB
  · simpa [Function.comp_def] using hcompC

end BallDensity
end
