import Critical.TransitArcRawField
import Critical.AnnulusFrozenJet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRawPrincipalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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

theorem Room.raw_principal_limit (h : g.Room (-M,b r,0)) (n : ℕ)
    (hf : HasDerivAt b v₁ r) (ht : Tendsto α atTop (𝓝[≠] 0))
    (h₁ : ∀ i, g.Room (-M,b (r+α i),0)) (f : UnitTorusDomain) :
    Tendsto (fun i => (α i)⁻¹ • ((g.gridPhase n (b (r+α i))).ref.D f -
      (g.gridPhase n (b r)).ref.D f)) atTop (𝓝 (kineticJet v₁ f)) := by
  have he : HasDerivAt (fun u => (-M,b u,(0:State))) (0,v₁,0) r :=
    (hasDerivAt_const _ _).prodMk (hf.prodMk (hasDerivAt_const _ _))
  have hp := raw_curve_chord he ht
  have hu := Room.frozen_jet_limit (j:=n) h₁ (fun _ => h) hp f
  refine hu.congr (fun i => ?_)
  dsimp only
  rw [(h₁ i).frozen_stage_principal,h.frozen_stage_principal,
    (h₁ i).principal_gridPhase,h.principal_gridPhase]

end Gauge
end Critical.Shield.Method.Vary
