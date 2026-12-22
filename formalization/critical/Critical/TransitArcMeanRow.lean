import Critical.TransitArcMeanProject
import Critical.TransitArcMeanPhysicalBalance
import Critical.TangentFourthLines
import Critical.TangentFlowPhysical
import Critical.TangentThirdRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanRowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

def readingVelocity (s g : ℝ) (v : State) : Bloc :=
  (0,s^2*v.1,2*g*v.2.1,v.2.2)

theorem reading_forward {s g : ℝ} (hs : 0 < s) (hg : 0 < g) (v : State) :
    forward s g (readingVelocity s g v) = (0,v,0) := by
  simp [readingVelocity,forward,mul_div_cancel_left₀ _ (pow_pos hs 2).ne',
    mul_div_cancel_left₀ _ (mul_pos (by norm_num : (0:ℝ) < 2) hg).ne']

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)

theorem Room.terminal_slots {s₀ : ℝ} (hs : 0 < s₀) (v : State) :
    h.terminalChannels p₀ v =
    (p₀.channels h s₀).channels (readingVelocity s₀ x.2.1 v) := by
  have he : x.2.1 * Real.sqrt (- -M) ≥ Real.pi := h.inside.strength.1
  have hg := pos_of_mul_pos_left (Real.pi_pos.trans_le he) (Real.sqrt_nonneg _)
  rw [← p₀.records_eq]
  unfold Room.records
  change _ = Cubic.readings _ _ (forward s₀ x.2.1 (readingVelocity s₀ x.2.1 v)).2.1 _
    (fun z => h.tangentJet n₀ z (forward s₀ x.2.1 (readingVelocity s₀ x.2.1 v))) y
  rw [reading_forward hs hg]
  unfold Room.terminalChannels
  dsimp only
  have ht : -(h.contact p₀.bound p₀.arc).s = y := neg_neg _
  rw [ht]
  rfl

theorem Room.terminal_row {s₀ : ℝ} (hs : 0 < s₀) (v : State) :
    Match.project (Cubic.paired law₀ (h.terminalChannels p₀ v)) =
    p₀.kineticRow h hw s₀ (readingVelocity s₀ x.2.1 v) := by
  let U := readingVelocity s₀ x.2.1 v
  have he : Cubic.paired law₀ (h.terminalChannels p₀ v) = p₀.pairedSymbol h hw s₀ U := by
    rw [h.terminal_slots p₀ hs,Shot.pairedSymbol_apply,Cubic.paired]
    refine congrArg TwoLoop.Return.Difference.Fourth.even (funext fun k => ?_)
    exact p₀.marginal_spectrum h hw s₀ U k
  rw [he,p₀.symbol_project]
  rfl

def Room.RowBalance (v : State) (L : Coordinates.Kinetic) (σ ε : ℝ) : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧
    ‖p₀.kineticRow h hw s₀ (readingVelocity s₀ x.2.1 v) - σ • L‖ ≤ ε*σ/32

theorem Room.RowBalance.cubic {ε : ℝ}
    (e : h.RowBalance p₀ hw v₁ L σ ε) : h.CubicBalance p₀ v₁ L σ ε := by
  obtain ⟨s₀,hs,hh⟩ := e
  apply Meter.projected_balance
  rw [h.terminal_row p₀ hw hs]
  exact hh

end Gauge
end Critical.Shield.Method.Vary
