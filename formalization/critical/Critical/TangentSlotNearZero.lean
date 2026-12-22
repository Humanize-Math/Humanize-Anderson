import Critical.TangentSlotNearMature
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearZeroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearZeroSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearZeroBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



/-- The null tangent direction incurs no spatial cost. -/
theorem silent_zero (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M c F D g ρ H : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M) {X : TangentV} {j : ℕ},
      ∀ hj : j < Tangent.Radii.count N A θ,
      d.Scalable X 0 c → 0 ≤ H → d.SilentTests X hj g H ρ F D := by
  obtain ⟨γ,_,h₁⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 h₁
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (switch_ready W φ m B)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop A₁,
    eventually_ge_atTop (1/β),eventually_ge_atTop (200*Real.pi)]
    with N hn₀ hn₁ hN hπ A θ M c F D g ρ H w s d X j hj hs hH
  intro l hl' t hx hu hl p _
  have hn' := d.fit.low
  have hr := h₁' A (hn₁.trans hn') s
  have hβ : 1/β ≤ Real.exp A := (hN.trans hn').trans (by linarith only [Real.add_one_le_exp A])
  have hsmall : Alarm.Thermal.Slender t := by
    have hh := hu.2.trans (d.radius_upper hj)
    have hπ' := hπ.trans hn'
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [hh,s.pos]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hh,Real.add_one_le_exp (-t)]
  have he := hs.slot_estimate (lagged hj) hl hx hr hβ
    (h₀' A (hn₀.trans hn') d.room.self_of_nhds hl hx hr hsmall) p
  simp only [mul_zero] at he
  let Q := d.calm (nearFace s N θ j) l p.1 t
  have hQ : MeasurableSet Q := d.calm_measured _ hl _ _
  have hcap := he.mono_measure (Measure.restrict_le_self (s:=Q))
  constructor
  · intro R _ _ _
    refine (cap_four hQ hcap).mono ?_
    have hp := d.fit.positive
    unfold insertionRate Cubic.Warm.loss radiusTime
    positivity
  intro R _ _
  have hfirst := Twin.first (Seed.product P : Measure (ℕ → Ω)) (OffBall.rawInfo W (testing R p.1)).le
  have hsecond := Twin.second (Seed.product P : Measure (ℕ → Ω)) (OffBall.rawInfo W (testing R p.1)).le
  refine (cap_four (hQ.prod hQ) (cap_on_twins hfirst hsecond hQ hcap)).mono ?_
  rw [mul_zero]
  have hp := d.fit.positive
  unfold insertionRate Cubic.Warm.loss radiusTime
  positivity


end Board
end Gauge
end Critical.Shield.Method.Vary
