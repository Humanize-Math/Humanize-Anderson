import Critical.TransitMomentFlight
import Critical.TransitWideRules

noncomputable section
namespace Critical.Trajectory
open Filter Set
open scoped Topology

/-- An additional convex restriction on the velocities at a point of the strip. -/
structure DirectionTest where
  allowed : ℝ → ℕ → (ℝ × Body × Body) → Set Body
  convex : ∀ M n u, Convex ℝ (allowed M n u)

namespace DirectionTest
variable (G : DirectionTest) (r : Rules)

def Near (M : ℝ) (n : ℕ) (w : ℝ × Body × Body) (v : Body) : Prop :=
  ∀ᶠ u in 𝓝[stateBox n] w, v ∈ G.allowed M n u

def limitRule : Rules :=
  { r with tests := fun M n =>
      { r.tests M n with
        allowed := fun u => (r.tests M n).allowed u ∩ G.allowed M n u
        convex := fun u => ((r.tests M n).convex u).inter (G.convex M n u) } }

theorem good {M : ℝ} {n : ℕ} {u : ℝ × Body × Body} {v : Body} :
    v ∈ ((G.limitRule r).tests M n).good u ↔
      v ∈ (r.tests M n).good u ∧ v ∈ G.allowed M n u :=
  ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem together {M : ℝ} {n : ℕ} {w : ℝ × Body × Body} {v : Body}
    (h : ∀ᶠ u in 𝓝[stateBox n] w, v ∈ (r.tests M n).good u) (hv : G.Near M n w v) :
    ∀ᶠ u in 𝓝[stateBox n] w, v ∈ ((G.limitRule r).tests M n).good u :=
  (h.and hv).mono fun _ hs => (G.good r).mpr hs

end DirectionTest
end Critical.Trajectory

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTestedFlightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


def testedFlight (G : Trajectory.DirectionTest) (f : ℕ) (b : ℕ → ℕ) (n : ℕ) (J R C : ℝ) (x : TangentV) : Prop :=
  let g := w.2.1.2.1
  let v := reverseVelocity (r₀) g x
  |2*g*v.2.1 - leading w.2.1*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) →
  ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) →
  ‖direction v‖ ≤ Real.exp (8*A) →
    s.Stubs w v N J R n f b ∧ G.Near N n w v

def TestedLedger (G : Trajectory.DirectionTest) (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (n : ℕ) (J R : ℝ) (f : ℕ) (len : ℕ → ℕ) : Prop :=
    let g := w.2.1.2.1
    let T := d.physicalReadings
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    ∀ a b, Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum d.fit d.small d.room (1,a,b,0) 0 = 0 →
      |(r₀)^2*initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      d.LocalPasses h hg hq a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled d.fit d.small (le_refl (endIndex))
        let F := P.spectrum (h₀) d.room (r₀) x
        F 0 = 0 →
        P.varianceRow (h₀) d.room (r₀) x = 0 →
        Tangent.Match.project F = 0 → testedFlight (s:=s) G (w:=w) (N:=N) (θ:=θ) f len n J R C x


end Board
end Gauge

open Lifts (MatrixData)
open Trajectory (activeStrip stateBox)
open Tangent Tangent.Match Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {C θ : ℝ}

def TestedFlight (G : Trajectory.DirectionTest) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M : ℝ) (hu : β ≤ 1/100000000)
    (f : ℕ) (len : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        ∃ (E : Set (ℕ → Ω)) (he : MeasurableSet E),
          ∀ hr : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
            Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N M),
          (Gauge.Board.create p hu hw hr he).TestedLedger G h hg hq n J R f len

end Critical.Shield.Method.Vary
