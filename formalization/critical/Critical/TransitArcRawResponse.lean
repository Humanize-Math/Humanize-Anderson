import Critical.TransitArcRawSolve
import Critical.TransitArcRawPrincipal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRawResponseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {Q Q' : (ℕ → Ω) → UnitTorusOperator} {t : ℝ}

theorem Room.raw_action (h : g.Room (-M,b r,0)) (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u)
    (hk : k ≤ g.grid.k) (hn : n ≤ k)
    (hf : HasDerivAt b v₁ r)
    (hs : ∀ᶠ u in 𝓝 r, Meter.Secure (g.gridPhase n (b u)) t a A)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase n (b u)) t a z) (Q z) r) :
    ∀ᵐ z ∂(law₀).restrict (h.safe k), ∀ f : UnitTorusL2,
      let ψ := hs.self_of_nhds.rawState z f
      Q z f = -Meter.reaction (g.gridPhase n (b r)) t a z (kineticJet v₁ ψ +
        h.jet (0,v₁,0) g.surface n z (ψ:UnitTorusL2)) := by
  have he : Tendsto (fun u => r+u) (𝓝[≠] (0:ℝ)) (𝓝 r) := by
    have hu : Tendsto (fun u : ℝ => u) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa only [add_zero] using hu.const_add r
  have hh : ∀ᶠ u in 𝓝 r, g.Room (-M,b u,0) :=
    ((tendsto_const_nhds (x:=-M)).prodMk_nhds
      (hf.continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x:=(0:State))))).eventually hw
  obtain ⟨α,hα,hα'⟩ := exists_seq_forall_of_frequently (he.eventually (hh.and hs)).frequently
  have h₁ := fun i => (hα' i).1
  have h₂ := fun i => (hα' i).2
  filter_upwards [h.raw_field_limit hw (hn.trans hk) (h.raw_clean hk hn) hf hα h₁,
    ae_restrict_of_ae hp] with z hz hp' f
  exact Meter.raw_response (Y₀:=fun u => g.gridPhase n (b u)) hs.self_of_nhds
    h₂ hα hp' (h.raw_principal_limit n hf hα h₁) hz f

end Gauge
end Critical.Shield.Method.Vary
