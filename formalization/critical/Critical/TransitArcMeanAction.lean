import Critical.TransitArcRawResponse
import Critical.TransitArcMeanMove
import Critical.TransitArcMeanPhysical
import Critical.PivotParameter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanActionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Room.net_action (h : g.Room (-M,b r,0)) (d : h.RawMotion n Γ I)
    (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u) (hn : n ≤ g.grid.k)
    (hf : HasDerivAt b v₁ r)
    (hs : ∀ᶠ u in 𝓝 r, Meter.Secure (g.gridPhase n (b u)) t a A)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase n (b u)) t a z) (Q z) r)
    (hg : Meter.Secure (g.gridPhase n (b r)) t (kinetic (b r)) M₁) :
    ∀ᵐ z ∂(law₀).restrict (h.safe n), ∀ f : UnitTorusL2,
      let ψ := hg.rawState z f
      d.net t a Q z f = -Meter.reaction (g.gridPhase n (b r)) t (kinetic (b r)) z
        (kineticJet v₁ ψ + (h.tangentJet n z (0,v₁,0) + d.response n z) (ψ:UnitTorusL2)) := by
  filter_upwards [h.raw_action hw hn le_rfl hf hs hp,h.tangentJet_eq hw hn (0,v₁,0)]
    with z hz hjet f
  refine hs.self_of_nhds.move_action hg (Q:=d.marked t a Q) (z:=z)
    (fun ψ => kineticJet v₁ ψ + (h.tangentJet n z (0,v₁,0) + d.response n z) (ψ:UnitTorusL2)) ?_ f
  intro l
  let R := Meter.reaction (g.gridPhase n (b r)) t a z
  change Q z l + (-(R*d.response n z*R)) l = _
  dsimp only [R]
  rw [hz l,hjet,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,← add_assoc]
  simp only [map_add,neg_add,Meter.Secure.rawState]

end Gauge
end Critical.Shield.Method.Vary
