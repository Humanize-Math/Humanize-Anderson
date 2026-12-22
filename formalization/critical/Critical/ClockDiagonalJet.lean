import Critical.ClockDiagonalLaw
import Critical.MeterLoss
import Critical.MeterTrack

/-! The two signed tests of the physical derivative. The field speed is evaluated
on the screened inverse of each of the finitely many Fourier probes. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)

def lowProbe (k : Grid 4) : Prop :=
  k = 0 ∨ ∃ i j : Fin 4, k = Difference.direction i j ∨ k = -Difference.direction i j

namespace Shot
variable (p : g.Shot y) (h : g.Room w)

def modeState (k : Grid 4) (z : ℕ → Ω) : UnitTorusDomain :=
  ⟨(h.contact p.bound p.arc).G z (torusOperatorMode 1 k),
    ((h.contact p.bound p.arc).inverse z).inDomain _⟩

def speedMode (v : Input) (D : (ℕ → Ω) → Operator) (k : Grid 4) (z : ℕ → Ω) :=
  let f := p.modeState h k z
  (-(Meter.refSum (radiusTime y) (kinetic w.2.1) k)^2) *
    (⟪kineticJet v.2.1 f + D z (f:UnitTorusL2),(f:UnitTorusL2)⟫_ℂ).re

def actualMode (v : Input) (k : Grid 4) :=
  p.speedMode h v (h.jet v g.surface (g.grid.firstFace y)) k

def signedMode (v : Input) (k : Grid 4) :=
  ∫ z in h.safe (g.grid.firstFace y), p.actualMode h v k z ∂ν₀

def pairedMode (v : Input) :=
  let X := p.observedMode 0 w
  ∫ z in h.safe (g.grid.firstFace y),
    (X z - ∫ u, X u ∂ν₀) * p.actualMode h v 0 z ∂ν₀

structure Physical (v : Input) (ε : ℝ) : Prop where
  field : ∀ k, lowProbe k → |p.signedMode h v k| ≤ ε
  mixed : |p.pairedMode h v| ≤ ε

end Shot

def PhysicalTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  (∀ n, stateBox n ⊆ r.domain N n) ∧
  ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
    ⌊A⌋₊ = n → N ≤ A → A < -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
    ∀ (p : g.Shot (-N/100)) (h : g.Room w), ∀ a ∈ (r.tests N n).good w,
      ‖kinetic a‖ ≤ moveCost r.K N r.δ →
      ‖direction a‖ ≤ Real.exp (8*A) ∧
      p.Physical h (direction a) (Real.exp (-(2*r.c*N)))

end Gauge
end Critical.Shield.Method.Vary
