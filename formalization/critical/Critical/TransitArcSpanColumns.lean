import Critical.TransitArcSpanWindow
import Critical.TransitArcSpanSamples
import Critical.TransitArcSpanPay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanColumnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "τ" => RealAxis.HeatSymbol.time

def SpanColumns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R ξ N C α : ℝ) :=
  ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → A ≤ 2*N →
    ∀ {x : State}, Trajectory.Body.Safe β J A x → ‖kinetic x‖ ≤ β/1024 →
    MeanPath.Interior (s.sample x) P R 0 →
    ∀ {y : ℝ}, s.Shot y → -A+Real.log 32/2 ≤ y → y < -β*A →
    ∀ (ha : ‖kinetic x‖ ≤ 1/8) (hr : 0 < τ (-y)/512),
      SingleColumn W hr (LinearFlow.Meter.centeredColumn
        (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) ha)
        (Real.sqrt (τ (-y))) (τ (-y)*(Real.sqrt N)⁻¹) N ξ C α

theorem span_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4)
    (R : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ J in atTop, ∃ α₀ > (0:ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ C, 2 ≤ C →
      ∀ᶠ N in atTop, SpanColumns W φ m B J R ξ N C α := by
  obtain ⟨D,H,c,_,hH,hc,he⟩ := span_samples W φ m b.profiles B
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp he
  have htend : Tendsto (legLimit (ξ/4)) atTop atTop :=
    tendsto_rpow_atTop (show 0 < ξ/4/16 by positivity)
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    simpa only [show Real.sqrt = fun x : ℝ => x^(1/2:ℝ) from funext Real.sqrt_eq_rpow] using
      tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [span_windows W φ m b hb hT R hξ] with J hJ
  refine ⟨c/2,by positivity,?_⟩
  intro α _ hα C hC
  filter_upwards [hJ,eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    htend.eventually (eventually_ge_atTop D),
    hsqrt.eventually (eventually_ge_atTop (4096*(2*H)))]
    with N hs hl hn hd hh A s h₁ h₂ x hx hsmall hi y p hstart hy ha
  have heq : τ (-y) = radiusTime y := by rw [time,neg_neg]; rfl
  rw [heq]
  intro hr
  have ht : radiusTime y ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
    (hy.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)))
  have hp := Real.sqrt_pos.mpr (Mass.pos y)
  have he₀ : -A ≤ y := by linarith only [hstart,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)]
  have he₁ := h₀ A (hl.trans h₁) (s.room_end hx.toInside hsmall) p he₀ hy hr
  refine span_column hp (Real.sq_sqrt (Mass.pos y).le) ht ha hn hC hH hh
    (by linarith only [hα] : 2*α ≤ c) (hs s h₁ h₂ hx hsmall hi p hstart hy ha hr) ?_
  intro i R hR
  have hR₀ : 0 ≤ R := le_trans (by unfold legLimit; have := zero_lt_one.trans_le hn; positivity) hR
  filter_upwards [he₁ i ((mul_le_mul_of_nonneg_right hd hp.le).trans hR)] with v hv
  exact hv i (by rw [dist_self]; positivity)

end Room
end Gauge
end Critical.Shield.Method.Vary
