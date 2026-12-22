import Critical.TransitArcScalarThirdPath
import Critical.TransitArcScalarThirdBase
import Critical.SpatialRestartSwitchRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcThirdWindowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual


variable {h} {e : State}
local notation "endTime" => -β*M


open Cubic.Ordered (Jumps Tiny basic marked Improved)




open Cubic.Feed.Scalar (ThirdSpeed cycles_actual third_speed)


structure ThirdWindows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R f d N : ℝ) : Prop where
  moving : MovingProbes m
  wide : Wide N
  count : 32*q.setup.loss.K ≤ N
  tiny : Tiny f N
  lift : CrudeLift W φ m B J R f d N
  turns : RawTurns W φ m B J R f d d N
  start : ThirdAtBase W φ m B J N

theorem third_windows
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4)
    (hβ : β ≤ 1/100000000) {R : ℝ} :
    ∀ᶠ J in atTop, ∀ f > (0:ℝ), f ≤ β/32 → ∀ d ≥ (0:ℝ),
      ∀ᶠ N in atTop, ThirdWindows W φ m B J R f d N := by
  filter_upwards [crude_windows W φ m b hb hT (R:=R),
    raw_turns W φ m b hb hT (by linarith only [hβ]) (R:=R)] with J hl ht f hf hf' d hd
  filter_upwards [hl f hf d hd, ht f hf (by linarith only [hf,hf']) d hd d,
    third_at_base W φ m b.profiles B J hβ,Cubic.Feed.wide,Cubic.Ordered.tiny hf,
    eventually_ge_atTop (32*q.setup.loss.K)] with N h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨b.moving,h₄,h₆,h₅,h₁,h₂,h₃⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
