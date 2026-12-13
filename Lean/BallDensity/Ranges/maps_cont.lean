import BallDensity.Ranges.angular_endpoints

noncomputable section
namespace BallDensity
open Real Set Filter
open scoped Topology


theorem maps_cont (l : ℝ) : Continuous (areaB l) ∧ Continuous (perimB l) ∧
    Continuous (areaC l) ∧ Continuous (perimC l) := by
  have hb : Continuous (beta l) := by unfold beta; fun_prop
  have hc : Continuous angleC := by unfold angleC; fun_prop
  have cs : Continuous seg := by unfold seg; fun_prop
  have ha : Continuous (alpha l) := hb.add continuous_const
  unfold areaB perimB areaC perimC
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop

end BallDensity
end
