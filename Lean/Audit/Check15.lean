import Audit.Check14

open BallDensity
open scoped ContDiff


-- These comparisons are about scalar formulas, not the two geometric infima.
example (l v : ℝ) (hl : densityParam l) (hv : l * Real.pi < v) :
    (perimB l (RB l v) < perimC l (RC l v) ↔ v < transitionArea l) ∧
    (perimB l (RB l v) = perimC l (RC l v) ↔ v = transitionArea l) ∧
    (perimC l (RC l v) < perimB l (RB l v) ↔ transitionArea l < v) :=
  scalar_order l v hl hv
