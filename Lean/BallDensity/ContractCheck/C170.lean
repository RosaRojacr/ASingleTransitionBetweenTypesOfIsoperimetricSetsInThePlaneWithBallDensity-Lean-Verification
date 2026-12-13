import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C170 : ∀ x : ℝ, 0 < x → StrictMonoOn (phi x) (Set.Ioi 0) := @BallDensity.phi_strictMono_right
#print axioms C170

end ContractCheck
end BallDensity
end
