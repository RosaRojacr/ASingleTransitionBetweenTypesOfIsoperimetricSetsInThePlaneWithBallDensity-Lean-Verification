import Acceptance.Check03

namespace BallDensity.Paper
open ContractCheck

example : ∀ l u v : ℝ, densityParam l → l * Real.pi < u → u < v → C l u ≤ B l u → C l v < B l v := explicitPersistence

end BallDensity.Paper
