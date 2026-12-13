import BallDensity.Geometry.minimizer_iff_compare

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C071
 theorem finite_weighted_mass_iff : ∀ (l : ℝ) (E : Set Plane), (0 < l ∧ l < 1) →
    NullMeasurableSet E (volume : Measure Plane) →
    ((∫⁻ x in E, ENNReal.ofReal (planeDensity l x) ∂volume) < ⊤ ↔
      (volume : Measure Plane) E < ⊤) := by
  intro l E hl hE
  have hlow :
      (∫⁻ x in E, ENNReal.ofReal l ∂(volume : Measure Plane)) ≤
        (∫⁻ x in E, ENNReal.ofReal (planeDensity l x) ∂(volume : Measure Plane)) := by
    apply MeasureTheory.lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (density_bounds l hl x).1
  have hupp :
      (∫⁻ x in E, ENNReal.ofReal (planeDensity l x) ∂(volume : Measure Plane)) ≤
        (∫⁻ x in E, (1 : ℝ≥0∞) ∂(volume : Measure Plane)) := by
    apply MeasureTheory.lintegral_mono
    intro x
    simpa using ENNReal.ofReal_le_ofReal (density_bounds l hl x).2
  rw [MeasureTheory.setLIntegral_const] at hlow hupp
  constructor
  · intro hfinite
    have hproduct : ENNReal.ofReal l * (volume : Measure Plane) E < ⊤ :=
      lt_of_le_of_lt hlow hfinite
    have hpositive : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.mpr hl.1).ne'
    rcases ENNReal.mul_lt_top_iff.mp hproduct with ⟨_, hvolume⟩ | hzero | hvolume
    · exact hvolume
    · exact (hpositive hzero).elim
    · simp [hvolume]
  · intro hfinite
    exact lt_of_le_of_lt (by simpa using hupp) hfinite


-- C062
 def contacts (c : Plane) (R : ℝ) : Set Plane := Metric.sphere 0 1 ∩ Metric.sphere c R

-- C063
 def contactLaw (c : Plane) (R k : ℝ) : Prop := (∃ u v : Plane, u ≠ v ∧ contacts c R = {u, v}) ∧ ∀ x ∈ contacts c R, inner ℝ x (x - c) = R * k

-- C064
 def cmvBshape (l : ℝ) (E : Set Plane) : Prop := IsOpen E ∧ IsConnected E ∧ Bornology.IsBounded E ∧ unitDisk ⊆ E ∧ ∃ (c : Plane) (R : ℝ), 0 < R ∧ contactLaw c R l ∧ frontier E = (Metric.sphere 0 1 \ Metric.ball c R) ∪ (Metric.sphere c R \ unitDisk)

-- C065
 def cmvCshape (E : Set Plane) : Prop := ∃ (c : Plane) (R : ℝ), 0 < R ∧ contactLaw c R 0 ∧ E = Metric.ball c R

end BallDensity

end
