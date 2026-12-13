import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C169 : ∀ y : ℝ, 0 < y → StrictMonoOn (fun x : ℝ => phi x y) (Set.Ioi 0) := @BallDensity.phi_strictMono_left
#print axioms C169

end ContractCheck
end BallDensity
end
