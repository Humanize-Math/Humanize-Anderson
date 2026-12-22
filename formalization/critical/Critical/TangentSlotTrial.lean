import Critical.TangentSlotHistory
import Critical.TransitSlotTests
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotTrialSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotTrialBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

def ViewTrials (n r : ℕ) (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b c F : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    d.ActiveViews p z.size x X (2*n*r+1) ∧
    ∀ j, ∀ hj : j < p.J, let H := d.request p z.size x X j
      d.LocalTests X hj p.g H c F ∧ d.PointRoute X j p.g H

def ViewPrices (C : ℝ) (n r : ℕ) : Prop :=
  d.DecisionSignals → d.SafeCost → A/2 ≤ -w.1 →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ c F, d.ViewTrials n r h hg hq a b c F → d.SlotTrials n r h hg hq a b c F

theorem view_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hp : Collar.normalized m) (hh : 103 < m.H) (n r : ℕ) :
    ∀ᶠ N in atTop, ∀ {A C θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.ViewPrices C n r := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((slot_discount (2*n*r+1)).and ((Gauge.account W φ m B).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (sensorCost q 1)))))
  have hv := slot_unit_128 W φ m B hp (by linarith only [hh])
  dsimp only at hv
  filter_upwards [eventually_ge_atTop A₀,hv] with N hN hv
  intro A C θ M w s d hsig hs hl h hg hq a b ha hb c F hf x X j hj H
  have hr : RateProbes s 1 := by
    intro i hi y j
    refine hp _ (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ j y
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  obtain ⟨hd,hacc,he⟩ := h₀' A (hN.trans d.fit.low)
  obtain ⟨hprev,hother⟩ := hf x
  obtain ⟨ht,hpt⟩ := hother j hj
  refine ⟨⟨ht,?_⟩,hpt⟩
  cases j with
  | zero => trivial
  | succ k =>
    intro _
    exact d.history_from_views hsig hs hr he (hacc s) h hg hq x X hj hd
      (hv d hs hl h hg hq ha hb x hj.le) hprev

end Board
end Gauge
end Critical.Shield.Method.Vary

