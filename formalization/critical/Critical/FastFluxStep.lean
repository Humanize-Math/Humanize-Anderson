import Critical.FastFluxProjection
import Critical.FastGainBound
import Critical.FastEuler

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastfluxprojectionFastGainBoundSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

open ProbabilityTheory Compare
variable {f : Modes.Sample Ω} {Q : Ω → Op} {c r J E : ℝ}

/-- The two heat contractions are for the uninserted sample. Each
involves a single explicit difference of screening multipliers. -/
def Contractions (μ : Measure Ω) (d : Modes.Sample Ω) (s t : ℝ)
    (a L : Coordinates.Kinetic) (P : Ω → Op) (σ τ E : ℝ) : Prop :=
  let X := ordinary d s a 0
  let T := observed d s a L P σ
  let Y := heatFlow d s t a
  let U := heatMark d s t a L P σ
  let b := primary μ d s a
  let v := velocity μ d s a L P σ
  |gain μ X Y - leading a*b^2*τ| +
    |gainMark μ X Y T U - (2*leading a*b*v+leadingMark a L*b^2)*τ| ≤ E

/-- Screen insertion is estimated with the time parameter held
fixed. Both differences are centered before taking their second moment. -/
structure Insertion (μ : Measure Ω) (d f : Modes.Sample Ω) (t : ℝ)
    (a L : Coordinates.Kinetic) (P Q : Ω → Op) (σ A B : ℝ) : Prop where
  large : 0 < A
  small : 0 < B
  initial : variance (ordinary d t a 0) μ ≤ A^2
  initialMark : variance (observed d t a L P σ) μ ≤ A^2
  change : variance (ordinary f t a 0 - ordinary d t a 0) μ ≤ B^2
  changeMark : variance (observed f t a L Q σ - observed d t a L P σ) μ ≤ B^2

theorem Insertion.cost (h : Insertion μ d f t a L P Q σ A B)
    (hd : Secure d t a M) (hf : Secure f t a H) (hp : Mark P) (hq : Mark Q) :
    |primary μ f t a - primary μ d t a| +
    |velocity μ f t a L Q σ - velocity μ d t a L P σ| ≤ 6*A*B+3*B^2 :=
  jump_cost (hd.ordinary_mem 0) (hf.ordinary_mem 0) (hd.observed_mem L hp σ)
    (hf.observed_mem L hq σ) h.large h.small h.initial h.initialMark h.change h.changeMark

def bill (μ : Measure Ω) (d : Modes.Sample Ω) (s : ℝ)
    (a L : Coordinates.Kinetic) (P : Ω → Op) (σ τ E A B : ℝ) :=
  E + (6*A*B+3*B^2) + localError (leading a) (leadingMark a L)
    (primary μ d s a) (velocity μ d s a L P σ) τ

theorem one_step (hd : Secure d s a H) (he : Secure d t a M) (hf : Secure f t a J)
    (hp : Mark P) (hq : Mark Q) (ha : 0 < leading a) (hb : 0 < primary μ d s a)
    (hr : c ≤ r) (hu : leading a*primary μ d s a*(r-c) ≤ 1/2)
    (hm : Contractions μ d s t a L P σ (r-c) E)
    (hj : Insertion μ d f t a L (changeScreen d s t a P) Q σ A B) :
    |primary μ f t a - advance (leading a) (primary μ d s a) c r| +
    |velocity μ f t a L Q σ - push (leading a) (leadingMark a L)
      (primary μ d s a) (velocity μ d s a L P σ) c r| ≤ bill μ d s a L P σ (r-c) E A B :=
  step_bound ha hb hr hu (hd.primary_step he) (hd.velocity_step he L hp σ)
    hm (hj.cost he hf (hd.transport_mark he hp) hq)

end Critical.LinearFlow.Meter

