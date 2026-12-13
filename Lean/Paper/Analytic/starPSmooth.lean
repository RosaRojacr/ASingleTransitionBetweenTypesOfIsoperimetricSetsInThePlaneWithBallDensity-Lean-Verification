import Paper.Scope.explicitPersistence
import Paper.Implicit.areaSmooth

noncomputable section
namespace BallDensity.Paper
open Set
open scoped ContDiff

theorem starPSmooth : ContDiffOn ℝ ∞ starP (Ioo 0 1) := by
  have harea : ContDiffOn ℝ ∞ transitionArea (Ioo 0 1) := areaSmooth
  have hgraph : ContDiffOn ℝ ∞ (fun l => (l, transitionArea l)) (Ioo 0 1) :=
    ContDiffOn.prodMk contDiffOn_id harea
  have hmaps : MapsTo (fun l => (l, transitionArea l)) (Ioo 0 1) {z | U z} := by
    intro l hl
    exact ⟨hl, (scalar_crossing l hl).1⟩
  have hB : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => B z.1 z.2) {z | U z} :=
    perimeter_at_area_inverse_joint_smooth.1
  have hcomp := ContDiffOn.comp hB hgraph hmaps
  exact hcomp

end BallDensity.Paper
end
