import Critical.TransitArcScalarEndTrace
import Critical.TangentDuoLedger
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVariableControlInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M

variable {U : ℝ} {hb : β ≤ 1/100000000}



open Cubic.Feed (endPrice traceBudget)

structure ScalarControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R f d₀ C U N M : ℝ)
    (hb : β ≤ 1/100000000) : Prop where
  window : ScalarWindow W φ m B J R f d₀ C N M hb
  start : ScalarStart W φ m B J N
  modes : AllModes W φ m B J R N
  whole : WholeModes W φ m B J R N
  angle : WholeAngle W φ m B J R N
  positive : 0 ≤ U
  pairs : PairModes W φ m B J R N U
  disc : 4*C ≤ Tangent.Origin.root N^20
  spacing : 100*Real.log N ≤ N
  small : ∀ {x : State}, Trajectory.Body.Safe β J M x → ‖kinetic x‖ ≤ Meter.radius

theorem scalar_controls
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hβ : β ≤ 1/100000000) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ J in atTop, ∃ U : ℝ, 0 ≤ U ∧ ∀ C ≥ (0:ℝ), ∀ f > (0:ℝ), f ≤ β/32 → ∀ d ≥ (0:ℝ),
    ∀ᶠ N in atTop, ∀ M ≥ N, Board.PathInputs W φ m B J R f d N M hβ →
      ScalarControl W φ m B J R f d C U N M hβ := by
  filter_upwards [scalar_windows W φ m b hB hT hβ hR,all_modes W φ m hB b hT R,
    trajectory_angles W φ m hB b hT R,all_pairs W φ m hB b hT R] with J hw hm ha hp
  obtain ⟨U,hU,hp⟩ := hp
  refine ⟨U,hU,?_⟩
  intro C hC f hf hf' d hd
  have hg := (tendsto_pow_atTop (show (20:ℕ) ≠ 0 by decide)).comp grows
  obtain ⟨T,hT'⟩ := eventually_atTop.1 Board.norm_kinetic_small
  filter_upwards [hw C hC f hf hf' d hd,hm,ha,hp,scalar_start_windows W φ m b B J hβ,
    hg.eventually (eventually_ge_atTop (4*C)),FlatBoard.terminal_log,eventually_ge_atTop T]
    with N hw hm ha hp hs ht hl hn M hM h
  exact ⟨hw M hM h,hs,hm.1,hm.2,ha,hU,hp,ht,hl,fun hx => hT' M (hn.trans hM) hx⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
