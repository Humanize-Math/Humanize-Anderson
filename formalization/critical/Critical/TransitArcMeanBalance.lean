import Critical.TransitArcMeanApplied
import Critical.TransitArcMeanChannel
import Critical.TransitArcMeanPlain
import Critical.TransitArcMeanMask
import Critical.TransitArcMeanFee

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanBalanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000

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


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}

local notation "Input" => ℝ × State × State
variable {w v₀ : Input} {α : ℕ → ℝ} {a₁ a₂ : ℕ → Input} {S : Set (ℕ → Ω)}
open Tangent

variable {v₁ : State}

variable {Q Q' : (ℕ → Ω) → UnitTorusOperator} {t : ℝ}



variable {M₁ : ℝ} (p₀ : g.Shot y)
local notation "n₀" => g.grid.firstFace y
local notation "t₀" => radiusTime y

def Room.terminalChannels (h : g.Room (-M,x,0)) (v : State) :=
  let c₀ := h.contact p₀.bound p₀.arc
  Cubic.readings c₀.a c₀.b.V v (h.safe n₀) (fun z => h.tangentJet n₀ z (0,v,0)) (-c₀.s)

def Room.CubicBalance (h : g.Room (-M,x,0)) (v : State) (L : Coordinates.Kinetic)
    (σ ε : ℝ) : Prop :=
  ∀ i j, |Meter.cosine (Cubic.paired law₀ (h.terminalChannels p₀ v) +
    Meter.metricSymbol (σ • L)) i j| ≤ ε*σ/8

theorem Room.CubicBalance.plain {h : g.Room (-M,b r,0)}
    (e : h.CubicBalance p₀ v₁ L σ (N^(-(2*δ))))
    (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u)
    (hf : HasDerivAt b v₁ r)
    (hs : ∀ᶠ u in 𝓝 r, Meter.Secure (g.gridPhase n₀ (b u)) t₀ a A)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase n₀ (b u)) t₀ a z) (Q z) r)
    (hg : Meter.Secure (g.gridPhase n₀ (b r)) t₀ (kinetic (b r)) M₁)
    (ht : t₀ ≤ 1) (hd : δ < 1/200) (hn : 1 ≤ N) (hm : N ≤ X) (hh : 256 ≤ X)
    (hX : 1/t₀ ≤ X) (hσ : 0 ≤ σ)
    (hS : (law₀).real (h.safe n₀)ᶜ*X^32 ≤ 1)
    (hi : Integrable (Meter.moved (g.gridPhase n₀ (b r)) t₀ a Q (kinetic (b r))) law₀)
    (hQ : ∀ᵐ z ∂law₀, ‖Meter.moved (g.gridPhase n₀ (b r)) t₀ a Q (kinetic (b r)) z‖ ≤ σ*X^14) :
    Room.PlainBalance (g.gridPhase n₀ (b r)) P t₀ a (kinetic (b r)) Q L σ (N^(-(2*δ))) := by
  let U := Meter.moved (g.gridPhase n₀ (b r)) t₀ a Q (kinetic (b r))
  let V := h.terminalChannels p₀ v₁
  let f := fun k => (Cubic.avg law₀ (V k k).tangent).re
  have he := h.terminal_form p₀ hw hf hs hp hg
  have hb (k) : (∫ z in h.safe n₀, Meter.signal t₀ (kinetic (b r)) U k z ∂law₀) = f k :=
    p₀.channel_mean h (h.safe_meas p₀.bound) hi he k
  intro i j
  refine (Meter.mean_cosine_loss (g:=f) ?_ (e i j)).trans
    (Meter.mean_loss_fee hd hn hm hh hσ measureReal_nonneg hS)
  intro k hk
  rw [← hb]
  exact Meter.signal_fade hg.positive ht hg.small hh hX hi (h.safe_meas p₀.bound) hQ hk

end Gauge
end Critical.Shield.Method.Vary
