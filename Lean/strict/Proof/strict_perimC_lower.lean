import strict.Proof.strict_angleC_bounds

noncomputable section
namespace BallDensity
open Real


/-- Direct perimeter lower bound from the actual C formula. -/
theorem strict_perimC_lower (l R : ℝ) (hl : densityParam l) (hR : 0 < R) :
    Real.pi * (1 + l) * R < perimC l R := by
  rcases hl with ⟨hl0, hl1⟩
  have hb := strict_angleC_bounds R hR
  have hp : 0 < Real.pi := Real.pi_pos
  unfold perimC
  have hcoef : Real.pi * (1 + l) / 2 < Real.pi - (1 - l) * angleC R := by
    have hmul : 0 < (1 - l) * (Real.pi / 2 - angleC R) :=
      mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hb.2)
    nlinarith
  have hscaled := mul_pos hR (sub_pos.mpr hcoef)
  nlinarith

end BallDensity

end
