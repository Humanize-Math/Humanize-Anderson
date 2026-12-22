import Critical.TransitTangentChord
import Critical.TransitFreezeRead
import Critical.MeterPath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeTracksInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
namespace Shot
variable (p : s.Shot y) (σ : ℝ) (f : Fourier → ℝ)

open Classical in
def stillObserved (w : Input) (z : ℕ → Ω) :=
  if h : s.Room w then f (Lens.image ((h.seen p.bound p.arc).atDamping σ z)) else 0

def stillJet (h : s.Room w) (v : Input) (D : (ℕ → Ω) → Operator) (z : ℕ → Ω) :=
  fderiv ℝ (Lens.pinnedTest (-y) σ f) (Lens.triple (h.contact p.bound p.arc) z)
    (h.trend (-y) v (D z))


end Shot

namespace Shot
variable (p : s.Shot (-Critical.Budget.a*Z))
def signedStill (h : s.Room w) (v : Input) (f : Fourier → ℝ) :=
  ∫ z in h.safe (s.grid.firstFace (-Critical.Budget.a*Z)),
    p.stillJet (Lens.dampRate Z) f h v
      (h.jet v s.surface (s.grid.firstFace (-Critical.Budget.a*Z))) z ∂ν₀


end Shot

def StillTracks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C α : ℝ) (n : ℕ)
    (w : Input) (d : State) : Prop :=
  ∀ {Z L : ℝ}, N ∈ Icc Z (2*Z) → (4/3)*N ≤ L → N < (n:ℝ)+1 →
    Vary.Site W φ m B J R N L n w →
    ‖direction d‖ ≤ Real.exp (8*max N (n:ℝ)) ∧
    ∀ g : Gauge W φ m B (max N (n:ℝ)), ∀ p : g.Shot (-Critical.Budget.a*Z),
      ∀ h : g.Room w, ∀ f, Controlled Z f →
        |p.signedStill h (direction d) f| ≤ (C/2)*Real.exp (-5*α*Z)


end Gauge
end Critical.Shield.Method.Vary
