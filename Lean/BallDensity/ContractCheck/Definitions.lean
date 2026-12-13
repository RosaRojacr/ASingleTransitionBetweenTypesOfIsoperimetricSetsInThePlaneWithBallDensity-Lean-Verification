import Mathlib
import BallDensity.Consequences.unit_disk_rigidity

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff

namespace ContractCheck
set_option maxHeartbeats 2000000

def referenceC001 (l : ℝ) : Prop := 0 < l ∧ l < 1

def referenceC002 (l : ℝ) : ℝ := Real.arccos l

def referenceC003 (l : ℝ) : ℝ := Real.sqrt (1-l^2)

def referenceC004 (t : ℝ) : ℝ := t - Real.sin t * Real.cos t

def referenceC005 (l R : ℝ) : ℝ := R^2 - 2*l*R + 1

def referenceC006 (l R : ℝ) : ℝ := Real.pi/2 - Real.arctan ((R-l)/sineA l)

def referenceC007 (l R : ℝ) : ℝ := beta l R + angleA l

def referenceC008 (R : ℝ) : ℝ := Real.pi/2 - Real.arctan R

def referenceC009 (l R : ℝ) : ℝ := 2*((Real.pi-beta l R)*R + l*alpha l R)

def referenceC010 (l R : ℝ) : ℝ := R^2 * (Real.pi - seg (beta l R)) + seg (alpha l R) - (1-l)*Real.pi

def referenceC011 (l R : ℝ) : ℝ := 2*R*(Real.pi-(1-l)*angleC R)

def referenceC012 (l R : ℝ) : ℝ := R^2*(Real.pi-(1-l)*seg (angleC R)) - (1-l)*seg (Real.pi/2-angleC R)



abbrev referenceC015 := EuclideanSpace ℝ (Fin 2)

def referenceC016 : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

def referenceC017 : Set Plane := Metric.ball 0 1

def referenceC018 (l R : ℝ) : Plane := Real.sqrt (R ^ 2 + 1 - 2 * l * R) • e1

def referenceC019 (R : ℝ) : Plane := Real.sqrt (1 + R ^ 2) • e1

def referenceC020 (l R : ℝ) : Set Plane := unitDisk ∪ Metric.ball (centerB l R) R

def referenceC021 (R : ℝ) : Set Plane := Metric.ball (centerC R) R

def referenceC022 (t : ℝ) (x : Plane) : Plane := (Real.cos t * x 0 - Real.sin t * x 1) • e1 + (Real.sin t * x 0 + Real.cos t * x 1) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Plane)

def referenceC023 (l : ℝ) : Set (Set Plane) := {E | ∃ R : ℝ, 0 ≤ R ∧ ∃ t : ℝ, E = rot t '' repB l R}

def referenceC024 : Set (Set Plane) := {E | ∃ R : ℝ, 0 < R ∧ ∃ t : ℝ, E = rot t '' repC R}

def referenceC025 (E : Set Plane) : Prop := ∃ (c : Plane) (r : ℝ), 0 < r ∧ E = Metric.ball c r ∧ E ⊆ unitDisk

def referenceC026 (E F : Set Plane) : Prop := ∀ᵐ x ∂(volume : Measure Plane), x ∈ E ↔ x ∈ F

def referenceC027 (l : ℝ) (x : Plane) : ℝ := if ‖x‖ ≤ 1 then l else 1




abbrev referenceC031 := VectorMeasure Plane Plane

def referenceC032 (μ : PlaneGradient) (i : Fin 2) : SignedMeasure Plane := VectorMeasure.mapRangeL (EuclideanSpace.proj (𝕜 := ℝ) i) μ

def referenceC033 (E : Set Plane) (μ : PlaneGradient) : Prop := μ.variation Set.univ < ⊤ ∧ ∀ (φ : Plane → ℝ), (∀ n : ℕ, ContDiff ℝ n φ) → HasCompactSupport φ → ∀ i : Fin 2, (μ.integral φ (ContinuousLinearMap.lsmul ℝ ℝ)) i = -(∫ x in E, (fderiv ℝ φ x) (EuclideanSpace.single i (1 : ℝ)))

def referenceC034 (E : Set Plane) : Prop := NullMeasurableSet E (volume : Measure Plane) ∧ ∃ μ : PlaneGradient, RepresentsGradient E μ

def targetC035 : Prop :=  ∀ (E : Set Plane) (μ ν : PlaneGradient), NullMeasurableSet E (volume : Measure Plane) → RepresentsGradient E μ → RepresentsGradient E ν → μ = ν


def referenceC037 (μ : PlaneGradient) : Set Plane := {x | (∀ r : ℝ, 0 < r → 0 < μ.variation (Metric.ball x r)) ∧ ∃ n : Plane, ‖n‖ = 1 ∧ Tendsto (fun r : ℝ => ((μ.variation (Metric.ball x r)).toReal)⁻¹ • μ (Metric.ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 n)}

def referenceC038 (E : Set Plane) : Set Plane := {x | ∃ μ : PlaneGradient, RepresentsGradient E μ ∧ x ∈ normalBoundary μ}

def referenceC039 : Measure Plane := Measure.hausdorffMeasure 1


def targetC041 : Prop :=  ∀ (E : Set Plane) (μ : PlaneGradient), NullMeasurableSet E (volume : Measure Plane) → RepresentsGradient E μ → reducedBoundary E = normalBoundary μ

def targetC042 : Prop :=  ∀ E : Set Plane, FinitePerim E → MeasurableSet (reducedBoundary E)

def targetC043 : Prop :=  ∀ (E : Set Plane) (μ : PlaneGradient), NullMeasurableSet E (volume : Measure Plane) → RepresentsGradient E μ → μ.variation = H1.restrict (reducedBoundary E)

def referenceC044 (E : Set Plane) : Prop := FinitePerim E ∧ (volume : Measure Plane) E < ⊤

def referenceC045 (l : ℝ) (E : Set Plane) : ℝ := ∫ x in E, planeDensity l x ∂(volume : Measure Plane)

def referenceC046 (l : ℝ) (E : Set Plane) : ℝ := ∫ x in reducedBoundary E, planeDensity l x ∂H1

def targetC047 : Prop :=  ∀ (l : ℝ) (E : Set Plane), (0 < l ∧ l < 1) → admissible E → IntegrableOn (planeDensity l) E (volume : Measure Plane) ∧ IntegrableOn (planeDensity l) (reducedBoundary E) H1




def targetC051 : Prop :=  ∀ (t : ℝ) (E : Set Plane), Isometry (rot t) ∧ (∀ x : Plane, rot (-t) (rot t x) = x) ∧ (volume : Measure Plane) (rot t '' E) = volume E ∧ H1 (rot t '' E) = H1 E

def targetC052 : Prop :=  ∀ (t : ℝ) (E : Set Plane), FinitePerim E → FinitePerim (rot t '' E) ∧ reducedBoundary (rot t '' E) = rot t '' reducedBoundary E

def targetC053 : Prop :=  ∀ (l t : ℝ) (E : Set Plane), (0 < l ∧ l < 1) → admissible E → admissible (rot t '' E) ∧ weightedArea l (rot t '' E) = weightedArea l E ∧ weightedPerimeter l (rot t '' E) = weightedPerimeter l E


def referenceC055 (l v : ℝ) (F : Set (Set Plane)) : Set ℝ := {p | ∃ E ∈ F, admissible E ∧ weightedArea l E = v ∧ weightedPerimeter l E = p}

def referenceC056 (l v : ℝ) : ℝ := sInf (values l v (familyB l))

def referenceC057 (l v : ℝ) : ℝ := sInf (values l v familyC)

def referenceC058 (l v : ℝ) : ℝ := sInf (values l v Set.univ)

def referenceC059 (l v : ℝ) (E : Set Plane) : Prop := admissible E ∧ weightedArea l E = v ∧ weightedPerimeter l E = isopProfile l v



def referenceC062 (c : Plane) (R : ℝ) : Set Plane := Metric.sphere 0 1 ∩ Metric.sphere c R

def referenceC063 (c : Plane) (R k : ℝ) : Prop := (∃ u v : Plane, u ≠ v ∧ contacts c R = {u, v}) ∧ ∀ x ∈ contacts c R, inner ℝ x (x - c) = R * k

def referenceC064 (l : ℝ) (E : Set Plane) : Prop := IsOpen E ∧ IsConnected E ∧ Bornology.IsBounded E ∧ unitDisk ⊆ E ∧ ∃ (c : Plane) (R : ℝ), 0 < R ∧ contactLaw c R l ∧ frontier E = (Metric.sphere 0 1 \ Metric.ball c R) ∪ (Metric.sphere c R \ unitDisk)

def referenceC065 (E : Set Plane) : Prop := ∃ (c : Plane) (R : ℝ), 0 < R ∧ contactLaw c R 0 ∧ E = Metric.ball c R

def targetC066 : Prop :=  ∀ (l : ℝ) (E : Set Plane), (0 < l ∧ l < 1) → (E ∈ familyB l ↔ E = unitDisk ∨ cmvBshape l E)

def targetC067 : Prop :=  ∀ E : Set Plane, E ∈ familyC ↔ cmvCshape E

def targetC068 : Prop :=  ∀ (c : Plane) (R : ℝ), 0 < R → admissible (Metric.ball c R) ∧ reducedBoundary (Metric.ball c R) = Metric.sphere c R ∧ (volume : Measure Plane) (Metric.ball c R) = ENNReal.ofReal (Real.pi * R ^ 2) ∧ H1 (Metric.sphere c R) = ENNReal.ofReal (2 * Real.pi * R)

def targetC069 : Prop :=  ∀ (l R : ℝ), (0 < l ∧ l < 1) → 0 ≤ R → admissible (repB l R)

def targetC070 : Prop :=  ∀ R : ℝ, 0 < R → admissible (repC R)


def targetC072 : Prop :=  (∀ l R : ℝ, (0 < l ∧ l < 1) → 0 < R → (R-1)^2 < ‖centerB l R‖^2 ∧ ‖centerB l R‖^2 < (R+1)^2 ∧ contactLaw (centerB l R) R l ∧ unitDisk ⊆ repB l R) ∧ (∀ R : ℝ, 0 < R → ‖centerC R‖^2 = 1 + R^2 ∧ contactLaw (centerC R) R 0)

def referenceC073 (ρ t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 2))) ρ ∩ {x | ρ * Real.cos t ≤ x 0}

def referenceC074 (ρ t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := (fun θ : ℝ => (WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ] : (EuclideanSpace ℝ (Fin 2)))) '' Set.Icc (-t) t










def referenceC084 (l R : ℝ) : ℝ := (1 - l * R) / Real.sqrt (discr l R)

def referenceC085 (l R ε : ℝ) : Plane := WithLp.toLp 2 ![chordX l R, ε * R * sineA l / Real.sqrt (discr l R)]

def referenceC086 (R ε : ℝ) : Plane := WithLp.toLp 2 ![1 / Real.sqrt (1 + R ^ 2), ε * R / Real.sqrt (1 + R ^ 2)]

def referenceC087 (l R : ℝ) : Set Plane := segment ℝ (Btip l R (-1)) (Btip l R 1)

def referenceC088 (l R : ℝ) : Set Plane := Metric.sphere 0 1 \ Metric.ball (centerB l R) R

def referenceC089 (l R : ℝ) : Set Plane := Metric.sphere (centerB l R) R \ unitDisk

def referenceC090 (l R : ℝ) : Set Plane := Metric.sphere (centerB l R) R ∩ Metric.closedBall 0 1

def referenceC091 (R : ℝ) : Set Plane := Metric.sphere (centerC R) R ∩ Metric.closedBall 0 1

def referenceC092 (R : ℝ) : Set Plane := Metric.sphere (centerC R) R \ unitDisk

def referenceC093 (R : ℝ) : Set Plane := Metric.sphere 0 1 ∩ Metric.closedBall (centerC R) R

def referenceC094 (c : Plane) (r ε θ : ℝ) : Plane := c + WithLp.toLp 2 ![ε * r * Real.cos θ, r * Real.sin θ]

def referenceC095 (c : Plane) (r ε t : ℝ) : Set Plane := (circlePoint c r ε) '' Set.Icc (-t) t

def targetC096 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → (R - 1) ^ 2 < ‖centerB l R‖ ^ 2 ∧ ‖centerB l R‖ ^ 2 < (R + 1) ^ 2 ∧ Btip l R 1 ≠ Btip l R (-1) ∧ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerB l R) R = {Btip l R 1, Btip l R (-1)}

def targetC097 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → unitDisk ⊆ repB l R ∧ ∀ P ∈ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerB l R) R, inner ℝ P (R⁻¹ • (P - centerB l R)) = (1 + R ^ 2 - ‖centerB l R‖ ^ 2) / (2 * R) ∧ (1 + R ^ 2 - ‖centerB l R‖ ^ 2) / (2 * R) = l ∧ InnerProductGeometry.angle P (P - centerB l R) = angleA l

def targetC098 : Prop :=  ∀ R : ℝ, 0 < R → ‖centerC R‖ ^ 2 = 1 + R ^ 2 ∧ (R - 1) ^ 2 < ‖centerC R‖ ^ 2 ∧ ‖centerC R‖ ^ 2 < (R + 1) ^ 2 ∧ Ctip R 1 ≠ Ctip R (-1) ∧ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerC R) R = {Ctip R 1, Ctip R (-1)} ∧ ∀ P ∈ Metric.sphere (0 : Plane) 1 ∩ Metric.sphere (centerC R) R, inner ℝ P (P - centerC R) = 0

def targetC099 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → BunitArc l R = closedSweep 0 1 (-1) (alpha l R) ∧ BouterArc l R = closedSweep (centerB l R) R 1 (Real.pi - beta l R) ∧ BinnerArc l R = closedSweep (centerB l R) R (-1) (beta l R) ∧ frontier (repB l R) = BunitArc l R ∪ BouterArc l R

def targetC100 : Prop :=  ∀ R : ℝ, 0 < R → CinnerArc R = closedSweep (centerC R) R (-1) (angleC R) ∧ CouterArc R = closedSweep (centerC R) R 1 (Real.pi - angleC R) ∧ ClensUnitArc R = closedSweep 0 1 1 (Real.pi / 2 - angleC R) ∧ InnerProductGeometry.angle (Ctip R 1) (Ctip R (-1)) = Real.pi - 2 * angleC R ∧ frontier (repC R) = CinnerArc R ∪ CouterArc R

def targetC101 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → let P := Btip l R 1; let c := centerB l R; InnerProductGeometry.angle P c = Real.pi - alpha l R ∧ InnerProductGeometry.angle (-P) (c - P) = angleA l ∧ InnerProductGeometry.angle (-c) (P - c) = beta l R ∧ alpha l R = beta l R + angleA l ∧ R = Real.sin (Real.pi - alpha l R) / Real.sin (beta l R) ∧ R = Real.sin (alpha l R) / Real.sin (beta l R)

def referenceC102 (l t : ℝ) : ℝ := l + sineA l * (Real.cos t / Real.sin t)

def referenceC103 (t : ℝ) : ℝ := Real.cos t / Real.sin t








def targetC111 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → chordX l R = -Real.cos (alpha l R) ∧ Bchord l R = Metric.closedBall (0 : Plane) 1 ∩ {x | x 0 = chordX l R} ∧ Bchord l R = Metric.closedBall (centerB l R) R ∩ {x | x 0 = chordX l R} ∧ BunitArc l R = Metric.sphere 0 1 ∩ {x | x 0 ≤ chordX l R} ∧ BouterArc l R = Metric.sphere (centerB l R) R ∩ {x | chordX l R ≤ x 0} ∧ Measure.hausdorffMeasure 1 (BunitArc l R) = ENNReal.ofReal (2 * alpha l R) ∧ Measure.hausdorffMeasure 1 (BouterArc l R) = ENNReal.ofReal (2 * R * (Real.pi - beta l R))

def targetC112 : Prop :=  ∀ R : ℝ, 0 < R → let k := 1 / Real.sqrt (1 + R ^ 2); segment ℝ (Ctip R (-1)) (Ctip R 1) = Metric.closedBall (0 : Plane) 1 ∩ {x | x 0 = k} ∧ CinnerArc R = Metric.sphere (centerC R) R ∩ {x | x 0 ≤ k} ∧ CouterArc R = Metric.sphere (centerC R) R ∩ {x | k ≤ x 0} ∧ Measure.hausdorffMeasure 1 (CinnerArc R) = ENNReal.ofReal (2 * R * angleC R) ∧ Measure.hausdorffMeasure 1 (CouterArc R) = ENNReal.ofReal (2 * R * (Real.pi - angleC R))

def targetC113 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → ∀ x : Plane, x ∉ contacts (centerB l R) R → (x ∈ reducedBoundary (repB l R) ↔ x ∈ BunitArc l R ∪ BouterArc l R)

def targetC114 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → H1 (contacts (centerB l R) R) = 0 ∧ BunitArc l R ∩ BouterArc l R = contacts (centerB l R) R

def targetC115 : Prop :=  ∀ R : ℝ, 0 < R → reducedBoundary (repC R) = CinnerArc R ∪ CouterArc R ∧ CinnerArc R ∩ CouterArc R = contacts (centerC R) R ∧ H1 (contacts (centerC R) R) = 0

def targetC116 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → H1 (BunitArc l R) = ENNReal.ofReal (2 * alpha l R) ∧ H1 (BouterArc l R) = ENNReal.ofReal (2 * R * (Real.pi - beta l R))

def targetC117 : Prop :=  ∀ R : ℝ, 0 < R → H1 (CinnerArc R) = ENNReal.ofReal (2 * R * angleC R) ∧ H1 (CouterArc R) = ENNReal.ofReal (2 * R * (Real.pi - angleC R))

def referenceC118 (q : ℝ) : Set Plane := {x | x 0 ≤ q}

def referenceC119 (q : ℝ) : Set Plane := {x | q ≤ x 0}

def referenceC120 (R : ℝ) : ℝ := 1 / ‖centerC R‖

def referenceC121 (l R : ℝ) : Set Plane := unitDisk ∩ chordLeft (chordX l R)

def referenceC122 (l R : ℝ) : Set Plane := Metric.ball (centerB l R) R ∩ chordRight (chordX l R)

def referenceC123 (R : ℝ) : Set Plane := unitDisk ∩ chordRight (CchordAbscissa R)

def referenceC124 (R : ℝ) : Set Plane := repC R ∩ chordLeft (CchordAbscissa R)

def targetC125 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → repB l R = BpieceUnit l R ∪ BpieceBall l R ∧ (volume : Measure Plane) (BpieceUnit l R ∩ BpieceBall l R) = 0 ∧ (volume : Measure Plane) (BpieceUnit l R) = ENNReal.ofReal (seg (alpha l R)) ∧ (volume : Measure Plane) (BpieceBall l R) = ENNReal.ofReal (R ^ 2 * seg (Real.pi - beta l R))

def targetC126 : Prop :=  ∀ R : ℝ, 0 < R → unitDisk ∩ repC R = CpieceUnit R ∪ CpieceBall R ∧ (volume : Measure Plane) (CpieceUnit R ∩ CpieceBall R) = 0 ∧ (volume : Measure Plane) (CpieceUnit R) = ENNReal.ofReal (seg (Real.pi / 2 - angleC R)) ∧ (volume : Measure Plane) (CpieceBall R) = ENNReal.ofReal (R ^ 2 * seg (angleC R))

def targetC127 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → weightedPerimeter l (repB l R) = perimB l R

def targetC128 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → weightedArea l (repB l R) = areaB l R

def targetC129 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → weightedPerimeter l (repC R) = perimC l R

def targetC130 : Prop :=  ∀ (l R : ℝ), densityParam l → 0 < R → weightedArea l (repC R) = areaC l R

def targetC131 : Prop :=  ∀ l : ℝ, densityParam l → weightedArea l (repB l 0) = l * Real.pi ∧ weightedPerimeter l (repB l 0) = 2 * l * Real.pi ∧ areaB l 0 = weightedArea l unitDisk ∧ perimB l 0 = weightedPerimeter l unitDisk


def targetC133 : Prop :=  ∀ (l v : ℝ), densityParam l → 0 < v → (values l v Set.univ).Nonempty

def targetC134 : Prop :=  ∀ l R : ℝ, densityParam l → 0 < R → let t := beta l R; let u := alpha l R; R = Real.sin u / Real.sin t ∧ perimB l R = 2*((Real.pi-t)*R + l*u) ∧ areaB l R = R^2*(Real.pi-t+Real.sin t*Real.cos t)+u-Real.sin u*Real.cos u-(1-l)*Real.pi

def targetC135 : Prop :=  ∀ l R : ℝ, densityParam l → 0 < R → let t := angleC R; R = 1/Real.tan t ∧ perimC l R = 2*(Real.pi-(1-l)*t)/Real.tan t ∧ areaC l R = (Real.pi-(1-l)*(t-Real.sin t*Real.cos t))/(Real.tan t)^2 - (1-l)*(Real.pi/2-t-Real.sin t*Real.cos t)

def targetC136 : Prop :=  ∀ l R : ℝ, densityParam l → 0 ≤ R → weightedArea l (repB l R) = areaB l R ∧ weightedPerimeter l (repB l R) = perimB l R

def targetC137 : Prop :=  ∀ l R : ℝ, densityParam l → 0 < R → weightedArea l (repC R) = areaC l R ∧ weightedPerimeter l (repC R) = perimC l R

def targetC138 : Prop :=  ∀ l t : ℝ, densityParam l → (∀ R : ℝ, 0 ≤ R → weightedArea l (rot t '' repB l R) = areaB l R ∧ weightedPerimeter l (rot t '' repB l R) = perimB l R) ∧ (∀ R : ℝ, 0 < R → weightedArea l (rot t '' repC R) = areaC l R ∧ weightedPerimeter l (rot t '' repC R) = perimC l R)










def referenceC148 (f : ℝ → ℝ) (x : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ f t = x}




def referenceC152 (f : ℝ → ℝ) (k : ℝ) : Prop := Set.BijOn f (Set.Ici 0) (Set.Ici k) ∧ StrictMonoOn f (Set.Ici 0) ∧ ∃ e : (Set.Ici (0 : ℝ)) ≃ₜ (Set.Ici k), ∀ R : Set.Ici (0 : ℝ), (e R : ℝ) = f (R : ℝ)



def referenceC155 (l : ℝ) : ℝ → ℝ := nonnegInv (areaB l)

def referenceC156 (l : ℝ) : ℝ → ℝ := nonnegInv (areaC l)


def targetC158 : Prop :=  ∀ l : ℝ, densityParam l → (∀ v : ℝ, l*Real.pi ≤ v → values l v (familyB l) = {perimB l (RB l v)}) ∧ (∀ v : ℝ, 0 < v → values l v familyC = {perimC l (RC l v)})

def targetC159 : Prop :=  ∀ l : ℝ, densityParam l → (∀ v : ℝ, l*Real.pi ≤ v → profileB l v = perimB l (RB l v)) ∧ (∀ v : ℝ, 0 < v → profileC l v = perimC l (RC l v))

def targetC160 : Prop :=  ∀ l : ℝ, densityParam l → ContDiffOn ℝ ∞ (RB l) (Ioi (l*Real.pi)) ∧ ContDiffOn ℝ ∞ (RC l) (Ioi 0)

def targetC161 : Prop :=  ∀ l : ℝ, densityParam l → ContDiffOn ℝ ∞ (profileB l) (Ioi (l*Real.pi)) ∧ ContDiffOn ℝ ∞ (profileC l) (Ioi 0)

def targetC162 : Prop :=  ∀ l : ℝ, densityParam l → (∀ v : ℝ, l*Real.pi < v → HasDerivAt (profileB l) (1/RB l v) v ∧ 0 < 1/RB l v) ∧ (∀ v : ℝ, 0 < v → HasDerivAt (profileC l) (1/RC l v) v ∧ 0 < 1/RC l v)

def targetC163 : Prop :=  ∀ l : ℝ, densityParam l → profileB l (l*Real.pi) = 2*l*Real.pi ∧ ContinuousWithinAt (profileB l) (Ici (l*Real.pi)) (l*Real.pi)

def targetC164 : Prop :=  ∀ l : ℝ, densityParam l → StrictMonoOn (profileB l) (Ici (l*Real.pi)) ∧ StrictMonoOn (profileC l) (Ioi 0)

def targetC165 : Prop :=  ∀ l : ℝ, densityParam l → (∀ (v : ℝ) (E : Set Plane), l*Real.pi ≤ v → E ∈ familyB l → weightedArea l E = v → ∃ t : ℝ, E = rot t '' repB l (RB l v)) ∧ (∀ (v : ℝ) (E : Set Plane), 0 < v → E ∈ familyC → weightedArea l E = v → ∃ t : ℝ, E = rot t '' repC (RC l v))

def referenceC166 (x y : ℝ) : ℝ := x * Real.arctan (y / x)





def referenceC171 (l R : ℝ) : ℝ := (R - l) * beta l R






def referenceC177 (l : ℝ) : ℝ := 2*l*Real.pi

def referenceC178 (l : ℝ) : ℝ → ℝ := nonnegInv (perimB l)

def referenceC179 (l : ℝ) : ℝ → ℝ := nonnegInv (perimC l)

def referenceC180 (l p : ℝ) : ℝ := areaB l (rB l p) - areaC l (rC l p)


def targetC182 : Prop :=  ∀ l : ℝ, densityParam l → ContinuousOn (rB l) (Ici (p0 l)) ∧ ContinuousOn (rC l) (Ici (p0 l)) ∧ ContDiffOn ℝ ∞ (rB l) (Ioi (p0 l)) ∧ ContDiffOn ℝ ∞ (rC l) (Ioi (p0 l))


def targetC184 : Prop :=  ∀ l : ℝ, densityParam l → ContinuousOn (commonAreaDiff l) (Ici (p0 l)) ∧ ContDiffOn ℝ ∞ (commonAreaDiff l) (Ioi (p0 l))




def targetC188 : Prop :=  ∀ l v : ℝ, densityParam l → l*Real.pi < v → p0 l < profileB l v ∧ rB l (profileB l v) = RB l v ∧ commonAreaDiff l (profileB l v) = v-areaC l (rC l (profileB l v))

def targetC189 : Prop :=  ∀ l v : ℝ, densityParam l → l*Real.pi < v → let p := profileB l v; (areaC l (rC l p) < v ↔ p < profileC l v) ∧ (areaC l (rC l p) = v ↔ p = profileC l v) ∧ (v < areaC l (rC l p) ↔ profileC l v < p)

def targetC190 : Prop :=  ∀ l v : ℝ, densityParam l → l*Real.pi < v → Real.sign (commonAreaDiff l (profileB l v)) = Real.sign (profileC l v-profileB l v)



def targetC193 : Prop :=  ∀ l v : ℝ, densityParam l → 0 < v → 2*Real.sqrt (Real.pi*l*v) < profileC l v

def referenceC194 (l : ℝ) : ℝ := sInf {p : ℝ | p0 l < p ∧ commonAreaDiff l p = 0}

def referenceC195 (l : ℝ) : ℝ := areaB l (rB l (pZero l))

def referenceC196 (l : ℝ) : ℝ := profileB l (transitionArea l)








def targetC204 : Prop :=  ∀ l : ℝ, densityParam l → transitionPerim l = pZero l ∧ transitionArea l = areaC l (rC l (transitionPerim l)) ∧ profileB l (transitionArea l) = transitionPerim l ∧ profileC l (transitionArea l) = transitionPerim l

def targetC205 : Prop :=  ∀ l v : ℝ, densityParam l → l*Real.pi < v → (v < transitionArea l ↔ profileB l v < transitionPerim l) ∧ (transitionArea l < v ↔ transitionPerim l < profileB l v)

def referenceC206 (l : ℝ) : Prop := l*Real.pi < transitionArea l ∧ (∀ v : ℝ, l*Real.pi < v → (profileB l v = profileC l v ↔ v = transitionArea l)) ∧ (∀ v ∈ Ioo (l*Real.pi) (transitionArea l), profileB l v < profileC l v) ∧ (∀ v ∈ Ioi (transitionArea l), profileC l v < profileB l v)

def targetC207 : Prop :=  ∀ l : ℝ, densityParam l → CrossingOrder l

def targetC208 : Prop :=  ∀ l : ℝ, densityParam l → RB l (transitionArea l) = rB l (transitionPerim l) ∧ RC l (transitionArea l) = rC l (transitionPerim l) ∧ 0 < RB l (transitionArea l) ∧ RB l (transitionArea l) < RC l (transitionArea l)

def targetC209 : Prop :=  ∀ l : ℝ, densityParam l → HasDerivAt (fun v => profileB l v - profileC l v) (1/RB l (transitionArea l) - 1/RC l (transitionArea l)) (transitionArea l) ∧ 0 < deriv (fun v => profileB l v - profileC l v) (transitionArea l)

def referenceC210 (z : ℝ × ℝ) : Prop := densityParam z.1 ∧ z.1*Real.pi < z.2

def referenceC211 (z : ℝ × ℝ) : Prop := densityParam z.1 ∧ 0 < z.2




def targetC215 : Prop :=  ContDiffOn ℝ ∞ (Function.uncurry RB) {z | U z} ∧ ContDiffOn ℝ ∞ (Function.uncurry RC) {z | Upos z}

def targetC216 : Prop :=  ContDiffOn ℝ ∞ (Function.uncurry profileB) {z | U z} ∧ ContDiffOn ℝ ∞ (Function.uncurry profileC) {z | Upos z}

def targetC217 : Prop :=  (∀ z : ℝ × ℝ, U z → ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g z ∧ ∀ᶠ w in 𝓝 z, U w ∧ 0 < g w ∧ areaB w.1 (g w) = w.2 ∧ g w = RB w.1 w.2) ∧ (∀ z : ℝ × ℝ, Upos z → ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g z ∧ ∀ᶠ w in 𝓝 z, Upos w ∧ 0 < g w ∧ areaC w.1 (g w) = w.2 ∧ g w = RC w.1 w.2)

def targetC218 : Prop :=  ContDiffOn ℝ ∞ transitionArea (Ioo 0 1)

def targetC219 : Prop :=  ContDiffOn ℝ ∞ transitionPerim (Ioo 0 1)

def targetC220 : Prop :=  (∀ l : ℝ, densityParam l → (∃! v : ℝ, l*Real.pi < v ∧ profileB l v = profileC l v) ∧ CrossingOrder l ∧ 0 < deriv (fun v => profileB l v - profileC l v) (transitionArea l) ∧ transitionPerim l = profileB l (transitionArea l)) ∧ ContDiffOn ℝ ∞ transitionArea (Ioo 0 1) ∧ ContDiffOn ℝ ∞ transitionPerim (Ioo 0 1)

def targetC221 : Prop :=  ∀ l : ℝ, densityParam l → ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g l ∧ ∀ᶠ m in 𝓝 l, U (m,g m) ∧ profileB m (g m) = profileC m (g m) ∧ g m = transitionArea m

def targetC222 : Prop :=  ∀ l v₀ v : ℝ, densityParam l → l*Real.pi < v₀ → v₀ < v → profileC l v₀ ≤ profileB l v₀ → profileC l v < profileB l v

def referenceC223 (l : ℝ) : Prop := ∀ v : ℝ, 0 < v → ∃ E : Set Plane, minimizer l v E

def referenceC224 (l : ℝ) : Prop := ∀ (v : ℝ) (E : Set Plane), 0 < v → minimizer l v E → ∃ F : Set Plane, AEset E F ∧ (familyA F ∨ cmvBshape l F ∨ cmvCshape F)

def targetC225 : Prop :=  ∀ (l v : ℝ) (E : Set Plane), (0 < l ∧ l < 1) → cmv_exhaustion l → 0 < v → minimizer l v E → ∃ F : Set Plane, AEset E F ∧ (familyA F ∨ F ∈ familyB l ∨ F ∈ familyC)

def targetC226 : Prop :=  ∀ (l : ℝ) (c : Plane) (r : ℝ), (0 < l ∧ l < 1) → 0 < r → Metric.ball c r ⊆ unitDisk → r ≤ 1 ∧ admissible (Metric.ball c r) ∧ weightedArea l (Metric.ball c r) = l * Real.pi * r ^ 2 ∧ weightedPerimeter l (Metric.ball c r) = 2 * l * Real.pi * r

def targetC227 : Prop :=  ∀ c : Plane, Metric.ball c 1 ⊆ unitDisk → c = 0 ∧ Metric.ball c 1 = unitDisk

def referenceC228 (l v : ℝ) : Set (Set Plane) := {E | minimizer l v E}

def referenceC229 (l v : ℝ) (F : Set (Set Plane)) : Set (Set Plane) := {E | ∃ X ∈ F, weightedArea l X = v ∧ AEset E X}

def referenceC230 (X : Set Plane) : Set (Set Plane) := {E | ∃ t : ℝ, AEset E (rot t '' X)}

def referenceC231 (l v : ℝ) : Set (Set Plane) := {E | ∃ c : Plane, Metric.ball c (Real.sqrt (v / (l * Real.pi))) ⊆ unitDisk ∧ AEset E (Metric.ball c (Real.sqrt (v / (l * Real.pi))))}

def targetC232 : Prop :=  ∀ (l v : ℝ), densityParam l → 0 < v → v ≤ l * Real.pi → ∃ E : Set Plane, familyA E ∧ admissible E ∧ weightedArea l E = v ∧ weightedPerimeter l E = 2 * Real.sqrt (Real.pi * l * v)

def targetC233 : Prop :=  ∀ (l v : ℝ), densityParam l → cmv_existence l → cmv_exhaustion l → 0 < v → v < l * Real.pi → ∀ E : Set Plane, minimizer l v E ↔ E ∈ smallDisks l v

def targetC234 : Prop :=  ∀ l : ℝ, densityParam l → cmv_existence l → cmv_exhaustion l → ∀ E : Set Plane, minimizer l (l * Real.pi) E ↔ AEset E unitDisk

def targetC235 : Prop :=  ∀ (l v : ℝ), densityParam l → cmv_existence l → cmv_exhaustion l → l * Real.pi < v → isopProfile l v = min (profileB l v) (profileC l v)

def targetC236 : Prop :=  ∀ (l v : ℝ), densityParam l → cmv_existence l → cmv_exhaustion l → l * Real.pi < v → v < transitionArea l → ∀ E : Set Plane, minimizer l v E ↔ E ∈ atVolumeAE l v (familyB l)

def targetC237 : Prop :=  ∀ (l v : ℝ), densityParam l → cmv_existence l → cmv_exhaustion l → v = transitionArea l → ∀ E : Set Plane, minimizer l v E ↔ E ∈ atVolumeAE l v (familyB l) ∨ E ∈ atVolumeAE l v familyC

def targetC238 : Prop :=  ∀ (l v : ℝ), densityParam l → cmv_existence l → cmv_exhaustion l → transitionArea l < v → ∀ E : Set Plane, minimizer l v E ↔ E ∈ atVolumeAE l v familyC

def targetC239 : Prop :=  ∀ (l v : ℝ), densityParam l → l * Real.pi ≤ v → ∃! R : ℝ, 0 ≤ R ∧ weightedArea l (repB l R) = v ∧ atVolumeAE l v (familyB l) = orbitAE (repB l R)

def targetC240 : Prop :=  ∀ (l v : ℝ), densityParam l → 0 < v → ∃! R : ℝ, 0 < R ∧ weightedArea l (repC R) = v ∧ atVolumeAE l v familyC = orbitAE (repC R)

def targetC241 : Prop :=  ∀ (l v : ℝ) (F : Set (Set Plane)), densityParam l → (F = familyB l ∨ F = familyC) → ∀ E ∈ atVolumeAE l v F, ∀ X ∈ atVolumeAE l v F, ∃ t : ℝ, AEset E (rot t '' X)

def targetC242 : Prop :=  ∀ (l R S : ℝ), densityParam l → 0 ≤ R → 0 < S → Disjoint (orbitAE (repB l R)) (orbitAE (repC S))

def targetC243 : Prop :=  ∀ l : ℝ, densityParam l → cmv_existence l → cmv_exhaustion l → ∃ R S : ℝ, 0 < R ∧ 0 < S ∧ minimizer l (transitionArea l) (repB l R) ∧ minimizer l (transitionArea l) (repC S) ∧ minSets l (transitionArea l) = orbitAE (repB l R) ∪ orbitAE (repC S) ∧ Disjoint (orbitAE (repB l R)) (orbitAE (repC S))

def referenceC244 (l v : ℝ) : Prop := (∃ X ∈ familyB l, minimizer l v X) ∧ (∃ X ∈ familyC, minimizer l v X)

def targetC245 : Prop :=  ∀ (l v : ℝ), densityParam l → cmv_existence l → cmv_exhaustion l → l * Real.pi < v → (bothMinimize l v ↔ v = transitionArea l)

def targetC246 : Prop :=  ∀ l : ℝ, densityParam l → cmv_existence l → cmv_exhaustion l → l * Real.pi < transitionArea l ∧ (∀ v : ℝ, l * Real.pi ≤ v → v ≤ transitionArea l → ∃ X ∈ familyB l, minimizer l v X) ∧ (∀ v : ℝ, transitionArea l ≤ v → ∃ X ∈ familyC, minimizer l v X)

def targetC247 : Prop :=  ∀ (l u v : ℝ), densityParam l → cmv_existence l → cmv_exhaustion l → 0 < u → u < v → (∃ X ∈ familyC, minimizer l u X) → ¬ ∃ Y ∈ familyB l, minimizer l v Y

def referenceC248 (l : ℝ) : Prop := (∀ v ∈ Ioo 0 (l*Real.pi), minSets l v = smallDisks l v) ∧ minSets l (l*Real.pi) = {E | AEset E unitDisk} ∧ (∀ v ∈ Ioo (l*Real.pi) (transitionArea l), minSets l v = atVolumeAE l v (familyB l)) ∧ minSets l (transitionArea l) = atVolumeAE l (transitionArea l) (familyB l) ∪ atVolumeAE l (transitionArea l) familyC ∧ (∀ v ∈ Ioi (transitionArea l), minSets l v = atVolumeAE l v familyC)

def targetC249 : Prop :=  ∀ l : ℝ, densityParam l → cmv_existence l → cmv_exhaustion l → FiveCases l

def targetC250 : Prop :=  ∀ l : ℝ, densityParam l → cmv_existence l → cmv_exhaustion l → FiveCases l ∧ (∀ (v : ℝ) (F : Set (Set Plane)), (F = familyB l ∨ F = familyC) → ∀ E ∈ atVolumeAE l v F, ∀ X ∈ atVolumeAE l v F, ∃ t : ℝ, AEset E (rot t '' X)) ∧ (∀ v : ℝ, l*Real.pi < v → (bothMinimize l v ↔ v = transitionArea l))
end ContractCheck
end BallDensity
