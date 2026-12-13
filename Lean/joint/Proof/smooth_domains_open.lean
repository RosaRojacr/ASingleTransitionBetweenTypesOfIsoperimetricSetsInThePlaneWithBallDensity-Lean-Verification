import Mathlib
import BallDensity.Data.discriminant_positive
import BallDensity.Arctan.phi_strictMono_right
import BallDensity.Segment.circularSegment_area_sample_angles
import BallDensity.Geometry.finite_weighted_mass_iff

noncomputable section

namespace BallDensity

open scoped ContDiff

-- C210
def U (z : ℝ × ℝ) : Prop := densityParam z.1 ∧ z.1 * Real.pi < z.2

-- C211
def Upos (z : ℝ × ℝ) : Prop := densityParam z.1 ∧ 0 < z.2

-- C212
theorem smooth_domains_open : IsOpen {z | U z} ∧ IsOpen {z | Upos z} := by
  have hleft : IsOpen {z : ℝ × ℝ | 0 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have hright : IsOpen {z : ℝ × ℝ | z.1 < 1} :=
    isOpen_lt continuous_fst continuous_const
  have harea : IsOpen {z : ℝ × ℝ | z.1 * Real.pi < z.2} := by
    apply isOpen_lt
    · exact continuous_fst.mul continuous_const
    · exact continuous_snd
  have hvol : IsOpen {z : ℝ × ℝ | 0 < z.2} :=
    isOpen_lt continuous_const continuous_snd
  constructor
  · have hset : {z : ℝ × ℝ | U z} =
        {z | 0 < z.1} ∩ ({z | z.1 < 1} ∩ {z | z.1 * Real.pi < z.2}) := by
      ext z
      simp [U, densityParam, and_assoc]
    rw [hset]
    exact hleft.inter (hright.inter harea)
  · have hset : {z : ℝ × ℝ | Upos z} =
        {z | 0 < z.1} ∩ ({z | z.1 < 1} ∩ {z | 0 < z.2}) := by
      ext z
      simp [Upos, densityParam, and_assoc]
    rw [hset]
    exact hleft.inter (hright.inter hvol)

end BallDensity
end
