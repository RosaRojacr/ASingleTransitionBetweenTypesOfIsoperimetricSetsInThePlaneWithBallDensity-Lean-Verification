import Next.LocalInverse.C159_implies_C216
import Next.CMV.C225
import Finish.Area.C128
import Finish.ArcLengths.C117

noncomputable section
namespace BallDensity.Paper
open Real Set MeasureTheory
open scoped ContDiff

-- The explicit analytic problem (§§2–5). No minimizer, geometry, or CMV hypothesis.
def B (l v : ℝ) := perimB l (RB l v)
def C (l v : ℝ) := perimC l (RC l v)
def starP (l : ℝ) := B l (transitionArea l)

def ExplicitTransition : Prop :=
  (∀ l : ℝ, densityParam l →
    l * π < transitionArea l ∧
    (∃! v : ℝ, l * π < v ∧ B l v = C l v) ∧
    B l (transitionArea l) = C l (transitionArea l) ∧
    (∀ v ∈ Ioo (l * π) (transitionArea l), B l v < C l v) ∧
    (∀ v ∈ Ioi (transitionArea l), C l v < B l v) ∧
    HasDerivAt (fun v => B l v - C l v)
      (1 / RB l (transitionArea l) - 1 / RC l (transitionArea l)) (transitionArea l) ∧
    0 < deriv (fun v => B l v - C l v) (transitionArea l)) ∧
  ContDiffOn ℝ ∞ transitionArea (Ioo 0 1) ∧ ContDiffOn ℝ ∞ starP (Ioo 0 1)

theorem explicitPersistence (l u v : ℝ) (hl : densityParam l) (hu : l * π < u)
    (huv : u < v) (h : C l u ≤ B l u) : C l v < B l v := by
  have bound : transitionArea l ≤ u := le_of_not_gt fun hlt =>
    (not_lt_of_ge h) ((scalar_order l u hl hu).1.mpr hlt)
  exact (scalar_order l v hl (hu.trans huv)).2.2.mpr (bound.trans_lt huv)

-- External textbook geometry restricted to the paper's candidates. The arc lengths,
-- lens/segment areas, profile identities and all comparisons are NOT hypotheses.
structure ArcGeometry : Prop where
  disk : ContractCheck.targetC226
  bArcs : ∀ l R : ℝ, densityParam l → 0 < R → admissible (repB l R) ∧
    weightedPerimeter l (repB l R) = l * (H1 (BunitArc l R)).toReal + (H1 (BouterArc l R)).toReal
  cArcs : ∀ l R : ℝ, densityParam l → 0 < R → admissible (repC R) ∧
    weightedPerimeter l (repC R) = l * (H1 (CinnerArc R)).toReal + (H1 (CouterArc R)).toReal
  rotate : ∀ (l t : ℝ) (E : Set Plane), densityParam l → (E ∈ familyB l ∨ E ∈ familyC) →
    admissible E → admissible (rot t '' E) ∧ weightedArea l (rot t '' E) = weightedArea l E ∧
      weightedPerimeter l (rot t '' E) = weightedPerimeter l E

-- Required scalar slopes and the precise intermediate statement for applying the IFT.
def Slopes : Prop := ∀ l v : ℝ, densityParam l → l * π < v →
  HasDerivAt (B l) (1 / RB l v) v ∧ HasDerivAt (C l) (1 / RC l v) v

def Transverse : Prop := ∀ l : ℝ, densityParam l →
  HasDerivAt (fun v => B l v - C l v)
    (1 / RB l (transitionArea l) - 1 / RC l (transitionArea l)) (transitionArea l) ∧
  0 < deriv (fun v => B l v - C l v) (transitionArea l)

#print axioms explicitPersistence
end BallDensity.Paper

end
