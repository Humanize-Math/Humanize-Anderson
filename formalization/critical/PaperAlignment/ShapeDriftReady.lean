import PaperAlignment.ShapeDriftParallel
import PaperAlignment.ShapeJumpSafety
import Critical.SpatialRestartPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeDriftReadySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeDriftReadyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
local notation "Dᵣ" => UnitTorusDomain
local notation "Z₀" => (ℕ → Ω)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
open Shot.Thermal Shot Cubic.Warm
open scoped ComplexConjugate
variable {t : ℝ} {e r : ℕ}

local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)
local notation "s₀" => (F₀.pinned rₛ)
local notation "zone" => Room.safe (h₀) (ind k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)

open Alarm.OffBall Alarm.Selection

/-- Conditions for local averaging of one earlier measurement. -/
def driftSlotReady (X : TangentV) : Prop :=
  d.DriftReserve ∧
  ∀ i, ∀ hi : i ≤ endIndex,
    (ν₀).real ((h₀).safe (ind i))ᶜ ≤ Real.exp (-256*((historyExponent m+90)*A)) ∧
      ∀ ρ, A^11*Real.sqrt ((F₀.pinned rₛ).grid.t (ind i+1)) ≤ ρ →
        d.driftProximity hi X ρ (Real.exp (-40*A))

theorem drift_slot_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (K : ℝ)
    (family : Alarm.Family m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hguard : SegmentClipping W φ ψ (restartPrice m K + 2) (B/2))
    (hscreens : SegmentScreens W φ ψ m 2 B (restartPrice m K + 13)) :
    ∀ᶠ R in atTop, ∀ J M θ : ℝ, 0 < θ → θ ≤ 1 → ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r : Set.Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned r) (-A,x,0) A θ M), (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r).rolling A x) P (-A/100) (2*R) → x.2.1 ≤ 1 →
      ∀ {C : ℝ}, Regime C A θ → ∀ X : TangentV, d.driftSlotReady X := by
  have hs := shape_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hguard hscreens
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hs] with R hs J M θ hθ ht'
  filter_upwards [hs (2*J),drift_slots W φ ψ m B M hθ ht',drift_reserve W φ ψ m B hh]
    with A hs hslot hres F r x d hp hthrough hw C g X
  have hA : A/2 ≤ -(-A,x,(0:State)).1 := (show A/2 ≤ A by linarith only [F.pos]).trans hp.1
  have h₀' : d.room.self_of_nhds.data.g ≤ 1 := by
    rw [Room.data,(values _ _ d.room.self_of_nhds.inside).2.1]
    exact hw
  have hr := hres d hA h₀'
  refine ⟨hr,?_⟩
  intro i hi
  refine ⟨?_,(hslot d hp g hr hi X).1⟩
  have hx : Trajectory.Body.Safe β (2*J) A x := by
    have hu := hp.2.2
    simpa only [neg_neg] using hu
  have hz := hs r.property (s:=F.pinned r) d.room.self_of_nhds (neg_neg A) hx hthrough
    ((F.pinned r).scheduled d.fit d.small hi) (d.radius_upper hi)
  refine hz.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right (restartPrice_reserve m K) F.pos.le,F.pos]


end Board
end Gauge
end Critical.Shield.Method.Vary
end
