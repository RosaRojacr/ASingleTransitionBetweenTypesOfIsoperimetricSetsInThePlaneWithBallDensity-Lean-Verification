import Mathlib
import BallDensity.Data.discriminant_positive
import BallDensity.Arctan.phi_strictMono_right

noncomputable section
namespace BallDensity
open Real Set

-- C171
def gapX (l R : ℝ) : ℝ := (R - l) * beta l R

-- C172
theorem halfGap : ∀ (l R : ℝ), densityParam l → 0 < R →
    (perimB l R - perimC l R) / 2 = l * angleA l + (1 - l) * R * angleC R - gapX l R ∧
    l * angleA l + (1 - l) * R * angleC R - gapX l R =
      l * (angleA l - gapX l R) + (1 - l) * (R * angleC R - gapX l R) := by
  intro l R _ _
  unfold perimB perimC alpha gapX
  constructor <;> ring

end BallDensity
end
