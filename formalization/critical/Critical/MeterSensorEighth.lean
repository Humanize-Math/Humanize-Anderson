import Critical.MeterSensorJoin
import Critical.TangentThermalSlotPrices
import Critical.TangentColumnBoard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sharedEighthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def EighthPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J C N θ M : ℝ) (n r : ℕ) : Prop :=
  ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    θ ≤ 1/5000000000 → d.Certified → d.SafeCost → d.ArcPrices (2*historyExponent m+60) →
    2 ≤ θ*r → d.Sound n r → d.Pulses → w ∈ Plate β J A →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |a| ≤ 2*C*Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1 ^ 2 →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ (x : TangentV) {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A θ,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        let H := d.request p z.size x X j
        ∀ c₀ F₀, d.SlotMoments n r X hj p.g H c₀ F₀ →
          ∀ c F D : ℝ, 0 < c → c*D ≤ 1/3200 → 0 ≤ F →
            d.SilentTests X hj p.g H c F D → d.InnerTests X hj p.g H c F D

theorem eighth_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J C θ M : ℝ) (hB : 0 < B)
    (hp : Collar.normalized m) (hh : 103 < m.H) (hβ : β ≤ 1/100000000)
    (hf : m.Profiles) (n r : ℕ) :
    ∀ᶠ N in atTop, EighthPrices W φ m B J C N θ M n r := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((Room.awake_cost q.setup.loss.K (awakeDepth θ+1)).and awake_allowance)
  filter_upwards [slot_prices W φ m B hp hh n r θ M,hot_prices W φ m hB hf n r θ M,
    room_prices W φ m B n r,first_strip W φ m B J C, unit_128 W φ m B hp (by linarith only [hh]),
    reserve_stamp W φ m B,living W φ m B (2*historyExponent m+60),travelled W φ m B,
    eventually_ge_atTop A₀,eventually_ge_atTop (Room.startFactor B),eventually_ge_atTop (4:ℝ)]
    with N ht hpt hroom he hu hr' hl' htravel ha₀ hA h₄
  intro A w s d hθ hcert hs hrate hθr hsound hr hP h hg hq a b ha ha' hb x j hj z p X H c₀ F₀ hx c F D hc hD hF hrest
  have hH : 0 ≤ H := by
    refine d.request_pos p ?_ x X hj.le
    have hn := zero_lt_one.trans_le h.ready.large
    change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
    positivity
  obtain ⟨hcost,h₂,h₆⟩ := h₀' A (ha₀.trans d.fit.low)
  have hw₀ : A/2 ≤ -w.1 := by linarith only [s.pos,hP.1]
  refine hrest.inner h hr (htravel d hw₀) hP hβ (hA.trans d.fit.low) (h₄.trans d.fit.low)
    hc hD hF hH hcost h₂ h₆ ?_
  cases j with
  | zero =>
    intro l hl t h₁ h₂ h₃ u
    exact he d hθ hr hP h hg hq ha' hb x hj l hl t h₁ h₂ u
  | succ i =>
    have hhot := ht d hcert hs hP hrate h hg hq ha hb x hj c₀ F₀ hx
    have hstrip := hpt d hcert hs hP h hg hq ha hb x hj c₀ F₀ hhot
    have hsc := hu d hs hw₀ h hg hq ha hb x hj.le
    have hrough := hroom d h hg hq hsound hθr x X hj rfl hH hsc hstrip.2
    have hA : d.Allow X hj H := hr' d hθ h hg hq x X hj
    exact hl' d hθ hr h hj X hH hsc hA hrough

end Board
end Gauge
end Critical.Shield.Method.Vary
