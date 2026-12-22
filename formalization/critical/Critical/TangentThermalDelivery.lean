import Critical.TangentThermalLedger

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalDeliverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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

def LocalTests (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, Room.SlotLocal W (d.testedMark X (lagged hj) h₁ hx p) p N θ c d' (radiusTime b)
        (insertionRate N*g^2*H/(radiusTime b)^3/4)

def Opening (X : TangentV) (hj : 0 < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices 0) (indices 1), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime 0) (rtime 1) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, Capped ν₀ 8 (d.testedMark X (lagged hj) h₁ hx p)
        (Cubic.Warm.reach N*H/(radiusTime b)^3/4)

def Carry (X : TangentV) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices (j+1)) (indices (j+2)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, d.Additions X hj h₁ hx p (Cubic.Warm.reach N*H/(radiusTime b)^3)

def Traced (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  d.LocalTests X hj g H c d' ∧ match j with
    | 0 => d.Opening X hj H
    | i+1 => d.Carry X (j:=i) hj H

def TracedPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) : Prop :=
  ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    θ ≤ 1/5000000000 → d.SafeCost → d.Pulses → ∀ {J}, w ∈ Plate β J A →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ (x : TangentV) {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A θ,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        let H := d.request p z.size x X j
        ∀ c F, d.Traced X hj p.g H c F → d.DirectionMoments X hj p.g H c F


theorem traced_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh₀ : 100 ≤ m.H)
    (hc : 32*(historyExponent m+512) ≤ crudePrice m + 2) :
    ∀ᶠ N in atTop, TracedPrices W φ m B N := by
  filter_upwards [kept_prices W φ m B hp hh₀ hc,reserve_stamp W φ m B] with N hf hu
  intro A θ M C w s d hk hs ha J hp ht hg hq a b hy hv x j hj z p X H c' F h
  refine hf d hs ha hp ht hg hq hy hv x hj c' F ?_
  cases j with
  | zero =>
    intro l hl t hx he h₁ q
    exact ⟨h.2 l hl t hx he q,h.1 l hl t hx he q⟩
  | succ i =>
    have hy' : d.Allow X hj H := hu d hk ht hg hq x X hj
    intro l hl t hx he h₁ q
    have hh := h.2 l hl t hx he q
    exact ⟨hh.entry ((d.level_le hj.le (Nat.le_succ i) ht).trans hl.1) hy' he,
      h.1 l hl t hx he q⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
