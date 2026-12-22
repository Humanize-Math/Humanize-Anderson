import Critical.TransitArcMeanContact
import Critical.TransitArcMeanAction

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanAppliedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable [StandardBorelSpace Ω] [Nonempty Ω] {Γ I : Type} [MeasurableSpace Γ] {M₁ : ℝ}


variable (p₀ : g.Shot y) (h : g.Room (-M,b r,0))
local notation "n₀" => g.grid.firstFace y
local notation "t₀" => radiusTime y

theorem Room.net_form (d : h.RawMotion n₀ Γ I)
    (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u)
    (hf : HasDerivAt b v₁ r)
    (hs : ∀ᶠ u in 𝓝 r, Meter.Secure (g.gridPhase n₀ (b u)) t₀ a A)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase n₀ (b u)) t₀ a z) (Q z) r)
    (hg : Meter.Secure (g.gridPhase n₀ (b r)) t₀ (kinetic (b r)) M₁) :
    ∀ᵐ z ∂(law₀).restrict (h.safe n₀), d.net t₀ a Q z =
      Shot.responseForm (h.contact p₀.bound p₀.arc) z v₁
        (h.tangentJet n₀ z (0,v₁,0) + d.response n₀ z) := by
  filter_upwards [h.net_action d hw p₀.bound hf hs hp hg] with z hz
  exact p₀.span_action h z _ v₁ _ hg hz

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Room.terminal_form
    (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u)
    (hf : HasDerivAt b v₁ r)
    (hs : ∀ᶠ u in 𝓝 r, Meter.Secure (g.gridPhase n₀ (b u)) t₀ a A)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase n₀ (b u)) t₀ a z) (Q z) r)
    (hg : Meter.Secure (g.gridPhase n₀ (b r)) t₀ (kinetic (b r)) M₁) :
    ∀ᵐ z ∂(law₀).restrict (h.safe n₀),
      Meter.moved (g.gridPhase n₀ (b r)) t₀ a Q (kinetic (b r)) z =
        Shot.responseForm (h.contact p₀.bound p₀.arc) z v₁ (h.tangentJet n₀ z (0,v₁,0)) := by
  filter_upwards [h.raw_action hw p₀.bound le_rfl hf hs hp,h.tangentJet_eq hw p₀.bound (0,v₁,0)]
    with z hz hjet
  rw [hjet]
  refine p₀.span_action h z _ v₁ _ hg ?_
  exact hs.self_of_nhds.move_action hg (Q:=Q) (z:=z)
    (fun ψ => kineticJet v₁ ψ + h.jet (0,v₁,0) g.surface n₀ z (ψ:UnitTorusL2)) hz

end Gauge
end Critical.Shield.Method.Vary
