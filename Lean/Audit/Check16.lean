import Audit.Check15

open BallDensity
open scoped ContDiff

example : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => perimB z.1 (RB z.1 z.2)) {z | U z} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => perimC z.1 (RC z.1 z.2)) {z | Upos z} :=
  perimeter_at_area_inverse_joint_smooth
