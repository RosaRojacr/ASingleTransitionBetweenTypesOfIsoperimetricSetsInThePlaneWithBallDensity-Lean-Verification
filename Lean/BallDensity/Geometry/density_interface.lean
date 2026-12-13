import BallDensity.Geometry.density_bounds

noncomputable section
namespace BallDensity
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff


-- C029
 theorem density_interface : ∀ (l : ℝ) (x : Plane), ‖x‖ = 1 → planeDensity l x = l := by
  intro l x hx
  simp [planeDensity, hx]

end BallDensity
end
