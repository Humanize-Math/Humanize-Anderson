import Critical.TransitArcMeanApplied
import Critical.SpatialRestartOrbitScaled
import Critical.TangentFlowSpacePairBands

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Room.turn_form
    (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u)
    (hf : HasDerivAt b v₁ r)
    (hs : ∀ᶠ u in 𝓝 r, Meter.Secure (g.gridPhase n₀ (b u)) t₀ a A)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase n₀ (b u)) t₀ a z) (Q z) r)
    (hg : Meter.Secure (g.gridPhase n₀ (b r)) t₀ (kinetic (b r)) M₁)
    (U : (ℕ → Ω) → UnitTorusOperator) (c₀ : ℝ) :
    let V := g.gridPhase n₀ (b r)
    let j := kinetic (b r)
    ∀ᵐ z ∂(law₀).restrict (h.safe n₀),
      Meter.moved V t₀ a Q j z + Shot.MotionData.charge
        (U:=fun z => ((-c₀:ℝ):ℂ) • U z) (Meter.reaction V t₀ j) z =
      Shot.responseForm (h.contact p₀.bound p₀.arc) z v₁
        (h.correctedJet U c₀ n₀ (0,v₁,0) z) := by
  intro V j
  filter_upwards [h.terminal_form p₀ hw hf hs hp hg] with z hz
  have he : Meter.reaction V t₀ j z = (h.contact p₀.bound p₀.arc).G z := by
    unfold V j
    rw [h.gridPhase_eq]
    exact p₀.span_reaction h z
  change Meter.moved V t₀ a Q j z = _ at hz
  rw [hz,Shot.MotionData.charge,he,Shot.responseForm,Shot.responseForm,correctedJet,
    Complex.ofReal_neg,neg_smul]
  let T := (h.contact p₀.bound p₀.arc).G z
  change _ + -(T*(-((c₀:ℂ) • U z))*T) = _
  noncomm_ring

theorem Room.scaled_form (d : h.RawMotion j Γ I) (c₀ : ℝ) (hc₀ : |c₀| ≤ 1)
    (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u)
    (hf : HasDerivAt b v₁ r)
    (hs : ∀ᶠ u in 𝓝 r, Meter.Secure (g.gridPhase n₀ (b u)) t₀ a A)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase n₀ (b u)) t₀ a z) (Q z) r)
    (hg : Meter.Secure (g.gridPhase n₀ (b r)) t₀ (kinetic (b r)) M₁) :
    let V := g.gridPhase n₀ (b r)
    let k := kinetic (b r)
    let d' := d.scaled (-c₀) (by rwa [abs_neg])
    ∀ᵐ z ∂(law₀).restrict (h.safe n₀),
      Meter.moved V t₀ a Q k z + Shot.MotionData.charge (U:=d'.response n₀)
        (Meter.reaction V t₀ k) z =
      Shot.responseForm (h.contact p₀.bound p₀.arc) z v₁
        (h.correctedJet (d.response n₀) c₀ n₀ (0,v₁,0) z) := by
  intro V k d'
  rw [show d'.response n₀ = fun z => ((-c₀:ℝ):ℂ) • d.response n₀ z from
    funext (d.scaled_response _ _ _)]
  exact h.turn_form p₀ hw hf hs hp hg _ _

end Gauge
end Critical.Shield.Method.Vary

