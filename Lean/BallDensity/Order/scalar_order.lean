import Mathlib
import BallDensity.Zero.scalar_crossing
import BallDensity.Joint.analytic_joint_smooth
import invariance.Proof.functionals_ae_congr
import uniqueness.Proof.reducedBoundary_of_gradient_of_unique
import geometry.Proof.gradientComponents_finite

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

-- C84
def chordX (l R : ℝ) : ℝ := (1 - l * R) / Real.sqrt (discr l R)

-- C85
def Btip (l R ε : ℝ) : Plane := WithLp.toLp 2 ![chordX l R, ε * R * sineA l / Real.sqrt (discr l R)]

-- C86
def Ctip (R ε : ℝ) : Plane := WithLp.toLp 2 ![1 / Real.sqrt (1 + R ^ 2), ε * R / Real.sqrt (1 + R ^ 2)]

-- C87
def Bchord (l R : ℝ) : Set Plane := segment ℝ (Btip l R (-1)) (Btip l R 1)

-- C88
def BunitArc (l R : ℝ) : Set Plane := Metric.sphere 0 1 \ Metric.ball (centerB l R) R

-- C89
def BouterArc (l R : ℝ) : Set Plane := Metric.sphere (centerB l R) R \ unitDisk

-- C90
def BinnerArc (l R : ℝ) : Set Plane := Metric.sphere (centerB l R) R ∩ Metric.closedBall 0 1

-- C91
def CinnerArc (R : ℝ) : Set Plane := Metric.sphere (centerC R) R ∩ Metric.closedBall 0 1

-- C92
def CouterArc (R : ℝ) : Set Plane := Metric.sphere (centerC R) R \ unitDisk

-- C93
def ClensUnitArc (R : ℝ) : Set Plane := Metric.sphere 0 1 ∩ Metric.closedBall (centerC R) R

-- C94
def circlePoint (c : Plane) (r ε θ : ℝ) : Plane := c + WithLp.toLp 2 ![ε * r * Real.cos θ, r * Real.sin θ]

-- C95
def closedSweep (c : Plane) (r ε t : ℝ) : Set Plane := (circlePoint c r ε) '' Set.Icc (-t) t

-- C118
def chordLeft (q : ℝ) : Set Plane := {x | x 0 ≤ q}

-- C119
def chordRight (q : ℝ) : Set Plane := {x | q ≤ x 0}

-- C120
def CchordAbscissa (R : ℝ) : ℝ := 1 / ‖centerC R‖

-- C121
def BpieceUnit (l R : ℝ) : Set Plane := unitDisk ∩ chordLeft (chordX l R)

-- C122
def BpieceBall (l R : ℝ) : Set Plane := Metric.ball (centerB l R) R ∩ chordRight (chordX l R)

-- C123
def CpieceUnit (R : ℝ) : Set Plane := unitDisk ∩ chordRight (CchordAbscissa R)

-- C124
def CpieceBall (R : ℝ) : Set Plane := repC R ∩ chordLeft (CchordAbscissa R)

-- C223
def cmv_existence (l : ℝ) : Prop := ∀ v : ℝ, 0 < v → ∃ E : Set Plane, minimizer l v E

-- C224
def cmv_exhaustion (l : ℝ) : Prop := ∀ (v : ℝ) (E : Set Plane), 0 < v → minimizer l v E → ∃ F : Set Plane, AEset E F ∧ (familyA F ∨ cmvBshape l F ∨ cmvCshape F)

-- C228
def minSets (l v : ℝ) : Set (Set Plane) := {E | minimizer l v E}

-- C229
def atVolumeAE (l v : ℝ) (F : Set (Set Plane)) : Set (Set Plane) := {E | ∃ X ∈ F, weightedArea l X = v ∧ AEset E X}

-- C230
def orbitAE (X : Set Plane) : Set (Set Plane) := {E | ∃ t : ℝ, AEset E (rot t '' X)}

-- C231
def smallDisks (l v : ℝ) : Set (Set Plane) := {E | ∃ c : Plane, Metric.ball c (Real.sqrt (v / (l * Real.pi))) ⊆ unitDisk ∧ AEset E (Metric.ball c (Real.sqrt (v / (l * Real.pi))))}

-- C244
def bothMinimize (l v : ℝ) : Prop := (∃ X ∈ familyB l, minimizer l v X) ∧ (∃ X ∈ familyC, minimizer l v X)

-- C248
def FiveCases (l : ℝ) : Prop := (∀ v ∈ Ioo 0 (l*Real.pi), minSets l v = smallDisks l v) ∧ minSets l (l*Real.pi) = {E | AEset E unitDisk} ∧ (∀ v ∈ Ioo (l*Real.pi) (transitionArea l), minSets l v = atVolumeAE l v (familyB l)) ∧ minSets l (transitionArea l) = atVolumeAE l (transitionArea l) (familyB l) ∪ atVolumeAE l (transitionArea l) familyC ∧ (∀ v ∈ Ioi (transitionArea l), minSets l v = atVolumeAE l v familyC)

-- C206
def CrossingOrder (l : ℝ) : Prop := l*Real.pi < transitionArea l ∧ (∀ v : ℝ, l*Real.pi < v → (profileB l v = profileC l v ↔ v = transitionArea l)) ∧ (∀ v ∈ Ioo (l*Real.pi) (transitionArea l), profileB l v < profileC l v) ∧ (∀ v ∈ Ioi (transitionArea l), profileC l v < profileB l v)

/-- The missing geometric assertion at fixed density, not a project axiom. -/
def Realizes (l : ℝ) : Prop :=
  (∀ v : ℝ, l*Real.pi ≤ v → profileB l v = perimB l (RB l v)) ∧
  (∀ v : ℝ, 0 < v → profileC l v = perimC l (RC l v))

theorem scalar_order (l v : ℝ) (hl : densityParam l) (hv : l*Real.pi < v) :
    (perimB l (RB l v) < perimC l (RC l v) ↔ v < transitionArea l) ∧
    (perimB l (RB l v) = perimC l (RC l v) ↔ v = transitionArea l) ∧
    (perimC l (RC l v) < perimB l (RB l v) ↔ transitionArea l < v) := by
  let p := perimB l (RB l v)
  have hv' := (mul_pos hl.1 Real.pi_pos).trans hv
  obtain ⟨b,c,_,_,bp,cp⟩ := profile_area_inverses l hl
  obtain ⟨x,hx⟩ := b v hv.le
  obtain ⟨y,hy⟩ := c v hv'.le
  obtain ⟨mb,ab,mc,ac⟩ := radius_strictMono l hl
  have hp : p0 l < p := ((endpoint_values l hl).2.1.symm).trans_lt (mb (mem_Ici.mpr le_rfl) x (bp v hv))
  obtain ⟨pq,pr,_,_,pp⟩ := perim_inverse_eq l hl
  have hr := (pp _ hp).2.le
  have hg : commonAreaDiff l p = v - areaC l (rC l p) := by
    rw [commonAreaDiff, show rB l p = RB l v from (pr _ x).1,hx]
  obtain ⟨_,hz,zero,_⟩ := unique_perimeter_zero l hl
  have anti := G_strictAnti l hl
  have hz' := ((pp _ hz).1).le
  have e : p < perimC l (RC l v) ↔ v < transitionArea l := by
    calc
      _ ↔ rC l p < RC l v := by rw [← mc.lt_iff_lt hr y,(pq _ hp.le).2]
      _ ↔ areaC l (rC l p) < v := by rw [← (ac.lt_iff_lt hr y),hy]
      _ ↔ commonAreaDiff l (pZero l) < commonAreaDiff l p := by rw [zero,hg,sub_pos]
      _ ↔ p < pZero l := anti.lt_iff_gt hz.le hp.le
      _ ↔ RB l v < rB l (pZero l) := by rw [← (mb.lt_iff_lt x hz'),(pq _ hz.le).1]
      _ ↔ v < transitionArea l := by rw [← (ab.lt_iff_lt x hz'),hx];rfl
  have e' : perimC l (RC l v) < p ↔ transitionArea l < v := by
    calc
      _ ↔ RC l v < rC l p := by rw [← mc.lt_iff_lt y hr,(pq _ hp.le).2]
      _ ↔ v < areaC l (rC l p) := by rw [← (ac.lt_iff_lt y hr),hy]
      _ ↔ commonAreaDiff l p < commonAreaDiff l (pZero l) := by rw [zero,hg,sub_neg]
      _ ↔ pZero l < p := anti.lt_iff_gt hp.le hz.le
      _ ↔ rB l (pZero l) < RB l v := by rw [← (mb.lt_iff_lt hz' x),(pq _ hz.le).1]
      _ ↔ transitionArea l < v := by rw [← (ab.lt_iff_lt hz' x),hx];rfl
  refine ⟨e,?_,e'⟩
  change p = _ ↔ _
  rw [le_antisymm_iff, le_antisymm_iff (a := v), ← not_lt, ← not_lt, e',e,not_lt,not_lt]

end BallDensity
end
