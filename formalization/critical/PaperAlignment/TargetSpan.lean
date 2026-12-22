import Critical.SpatialRestartOrbitAdaptiveMean
import Critical.TransitArcSpanColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetSpanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def TargetUniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R ξ N : ℝ) :=
  ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → A ≤ 2*N →
    ∀ {x : State}, Trajectory.Body.Safe β J A x → ‖kinetic x‖ ≤ β/1024 → MeanPath.Interior (s.sample x) P R (terminalValue (s.sample x) P) →
    ∀ {y : ℝ}, s.Shot y → -A+Real.log 32/2 ≤ y → y < -β*A →
    ∀ (ha : ‖kinetic x‖ ≤ 1/8) (hr : 0 < radiusTime y/512) (i j : UnitTorus),
      EntryPrice ν₀ hr (LinearFlow.Meter.centeredColumn
        (s.gridPhase (s.grid.firstFace y) x) (radiusTime y) (kinetic x) ha) i j
        (radiusTime y*(Real.sqrt N)⁻¹/blockScale (Real.sqrt (radiusTime y))*N^(ξ/256))

theorem target_uniform [Nonempty Ω]
    (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) (hR : 5*R ≤ rates.height φ β J) (hξ : 0 < ξ) :
    ∀ᶠ N in atTop, TargetUniform W φ m B J R ξ N := by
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



theorem target_windows [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4)
    (R : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ J in atTop, ∀ᶠ N in atTop, TargetUniform W φ m B J R ξ N := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m 2 b.profiles b.moving hb
  filter_upwards [large_height φ (rateAt D) q.beta (5*R/4)] with J hJ
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m 2 B J (rateAt D)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m 2 B J e b.profiles b.moving
    (by norm_num) hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from (MeanPath.first W φ m 2 J _ b.profiles b.moving hb hu)
    hp (h J _ e (le_max_right _ _) hu)
  exact target_uniform ht hu b.moving b.profiles (by linarith only [hJ]) hξ



variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "τ" => RealAxis.HeatSymbol.time

def TargetColumns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R ξ N C α : ℝ) :=
  ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → A ≤ 2*N →
    ∀ {x : State}, Trajectory.Body.Safe β J A x → ‖kinetic x‖ ≤ β/1024 →
    MeanPath.Interior (s.sample x) P R (terminalValue (s.sample x) P) →
    ∀ {y : ℝ}, s.Shot y → -A+Real.log 32/2 ≤ y → y < -β*A →
    ∀ (ha : ‖kinetic x‖ ≤ 1/8) (hr : 0 < τ (-y)/512),
      SingleColumn W hr (LinearFlow.Meter.centeredColumn
        (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) ha)
        (Real.sqrt (τ (-y))) (τ (-y)*(Real.sqrt N)⁻¹) N ξ C α

theorem target_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4)
    (R : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ J in atTop, ∃ α₀ > (0:ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ C, 2 ≤ C →
      ∀ᶠ N in atTop, TargetColumns W φ m B J R ξ N C α := by
  obtain ⟨D,H,c,_,hH,hc,he⟩ := span_samples W φ m b.profiles B
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp he
  have htend : Tendsto (legLimit (ξ/4)) atTop atTop :=
    tendsto_rpow_atTop (show 0 < ξ/4/16 by positivity)
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    simpa only [show Real.sqrt = fun x : ℝ => x^(1/2:ℝ) from funext Real.sqrt_eq_rpow] using
      tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [target_windows W φ m b hb hT R hξ] with J hJ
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



variable {α α' : ℝ}
omit [Nonempty Ω] in
theorem TargetColumns.decrease (h : TargetColumns W φ m B J R ξ N C α)
    (hn : 1 ≤ N) (ha : α' ≤ α) : TargetColumns W φ m B J R ξ N C α' := by
  intro A s hl hu x hx hk hs y p hz hy hv hτ
  have hh := h s hl hu hx hk hs p hz hy hv hτ
  refine ⟨hh.size,?_⟩
  intro z L hL u hd
  refine (hh.localize z L hL u hd).mono ?_
  have hN := zero_lt_one.trans_le hn
  have ht := RealAxis.HeatSymbol.time_pos (-y)
  have he : 0 < LinearFlow.Meter.legLimit (ξ/4) N := by
    unfold LinearFlow.Meter.legLimit
    positivity
  have hd' : 0 ≤ L := (mul_nonneg he.le (Real.sqrt_nonneg (RealAxis.HeatSymbol.time (-y)))).trans hL
  have hb : 0 < LinearFlow.Meter.blockScale (Real.sqrt (RealAxis.HeatSymbol.time (-y))) :=
    by unfold LinearFlow.Meter.blockScale; positivity
  gcongr


end Room
end Gauge
end Critical.Shield.Method.Vary
