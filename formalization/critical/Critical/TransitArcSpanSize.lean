import Critical.TransitArcSpanRecord
import Critical.TransitArcSpanUniform

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanSizeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



variable {x : State}
open Scan


open LinearFlow.Meter
variable {ξ : ℝ}

def SpanUniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R ξ N : ℝ) :=
  ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → A ≤ 2*N →
    ∀ {x : State}, Trajectory.Body.Safe β J A x → ‖kinetic x‖ ≤ β/1024 → MeanPath.Interior (s.sample x) P R 0 →
    ∀ {y : ℝ}, s.Shot y → -A+Real.log 32/2 ≤ y → y < -β*A →
    ∀ (ha : ‖kinetic x‖ ≤ 1/8) (hr : 0 < radiusTime y/512) (i j : UnitTorus),
      EntryPrice ν₀ hr (LinearFlow.Meter.centeredColumn
        (s.gridPhase (s.grid.firstFace y) x) (radiusTime y) (kinetic x) ha) i j
        (radiusTime y*(Real.sqrt N)⁻¹/blockScale (Real.sqrt (radiusTime y))*N^(ξ/256))

theorem span_uniform [Nonempty Ω]
    (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) (hR : 5*R ≤ rates.height φ β J) (hξ : 0 < ξ) :
    ∀ᶠ N in atTop, SpanUniform W φ m B J R ξ N := by
  obtain ⟨C,hC,hc'⟩ := prefix_span hc hz hmv hm
  obtain ⟨M₀,h₀⟩ := eventually_atTop.mp hc'
  filter_upwards [span_prices hC.le hξ,eventually_ge_atTop M₀,eventually_ge_atTop (1:ℝ)]
    with N he hN hn A s hl hu x hx hsmall hi y p hstart hy ha hr i j
  have ht : radiusTime y ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
    (hy.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)))
  have h := s.room_end hx.toInside hsmall
  have hj := span_strict p hy
  obtain ⟨v,hv⟩ := span_sync s x (neg_neg A)
  have heq : -(-A,x,(0:State)).1 = A := neg_neg A
  have hf := congrArg (fun z : ℝ => ⌊z⌋₊) heq
  have ht' := hy.trans_eq (congrArg (fun z => -β*z) heq.symm)
  obtain ⟨hk,_,_⟩ := h.pulse_arc v heq.ge hf hj p.arc ht'
  change s.grid.firstFace y < (v.sample x).r.k at hk
  rw [hv] at hk
  have ho := span_before s hx hi hk.le hR
  have h₁ := span_start (x:=x) s hstart
  rw [← hv] at ho h₁
  refine p.span_size h ha ht (zero_lt_one.trans_le hn) (hn.trans hl) hC.le
    (he hl hu) hr ?_ i j
  exact h₀ A (hN.trans hl) h v heq heq.ge hf hj ho p.arc ht' h₁ 4 (by decide)

end Room
end Gauge
end Critical.Shield.Method.Vary
