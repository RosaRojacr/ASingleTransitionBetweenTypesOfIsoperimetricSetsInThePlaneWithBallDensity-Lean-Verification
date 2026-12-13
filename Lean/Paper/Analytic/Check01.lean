import Paper.Analytic.explicitTransition

noncomputable section
namespace BallDensity.Paper
open Set
open scoped ContDiff


example : ∀ l u v : ℝ, densityParam l → l * Real.pi < u → u < v →
    C l u ≤ B l u → C l v < B l v := explicitPersistence

#print axioms explicitTransition
#print axioms explicitPersistence
end BallDensity.Paper

end
