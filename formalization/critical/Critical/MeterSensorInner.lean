import Critical.MeterSensorInterior
import Critical.TangentThermalSupply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sensorInnerSharedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def InnerPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) : Prop :=
  ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    d.DecisionSignals → d.SafeCost → ∀ {J}, w ∈ Plate β J A →
    0 < θ → ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ (x : TangentV) {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A θ,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        let H := d.request p z.size x X j
        ∀ c F, nearThreshold m φ M ≤ F →
        d.InnerTests X hj p.g H c F (163850*focusRatio m) → d.LocalTests X hj p.g H c F
theorem inner_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh₀ : 100 ≤ m.H)
    (hd : DecisionJets W φ m B) (hβ : β ≤ 1/100000000)
    (hc : 32*(historyExponent m+512) ≤ crudePrice m + 2) :
    ∀ᶠ N in atTop, InnerPrices W φ m B N := by
  let γ := (Room.open_focused q).choose
  let L := focusRatio m
  have hx := (Room.open_focused q).choose_spec.2
  obtain ⟨hpos,hdep,hc'⟩ := focusRatio_ge m
  have he : 7 ≤ γ*L := by
    unfold γ L
    linarith only [hc',historyExponent_nonneg m]
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (hx.and ((switch_ready W φ m B).and
    ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))).and
      (ring_threshold he))))
  filter_upwards [unit_128 W φ m B hp hh₀,paired_prices W φ m B hp hh₀ hc,
    eventually_ge_atTop A₀,eventually_ge_atTop (200*Real.pi),
    eventually_ge_atTop L] with N hu hw ho hN hL
  intro A θ M C w s d hs' hsafe J hplate hθ ht hg hq a b hy hv x j hj z p X H c' F hF h
  obtain ⟨hopen,hs,hz,_,hring,hshort,hleak⟩ := h₀' A (ho.trans d.fit.low)
  have hsc := hu d hsafe (by linarith only [s.pos,hplate.1]) ht hg hq hy hv x hj.le
  have hH : 0 ≤ H := by
    refine d.request_pos p ?_ x X hj.le
    have hn := zero_lt_one.trans_le ht.ready.large
    change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
    positivity
  refine hw d hsafe hplate ht hg hq hy hv x hj c' F ?_
  refine h.paired hdep hs' hd ht hθ hF hβ hplate hsc hc' ?_ hH
  intro l hl t hh ht'
  refine Room.Focused.ringScale (h:=d.room.self_of_nhds) (hopen d.room.self_of_nhds hl.le hh (hs s) ?_ hpos)
    hpos (hL.trans d.fit.low) hl ht' (hs s) hz hshort hleak hring
  refine ⟨Real.exp_le_one_iff.mpr (by linarith only [s.pos,ht']),?_⟩
  rw [← le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
  linarith only [Real.add_one_le_exp (-t),ht',hN,d.fit.low]

end Board
end Gauge
end Critical.Shield.Method.Vary
