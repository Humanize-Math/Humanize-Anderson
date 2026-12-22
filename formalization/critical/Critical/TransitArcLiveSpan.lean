import Critical.TransitArcLive
import Critical.TransitArcVisitRates
import Critical.TransitArcWire

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcLiveSpanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N




variable {x y : State} {i : Cutoff}


theorem MassComparison.live_local (clock₀ : Meter.ClockExtension)
    (f : MassComparison W φ m B J V γ N U κ)
    (h : StripRange W φ m B J γ N)
    (hr : VisitRates W φ m B J V γ N r κ)
    (hu : N*clock₀.C*modePrice κ N ≤ localPrice κ N) :
    LocalSpan W φ m B J V r N (h.live clock₀) (localPrice κ N) := by
  intro L M hm hl hL hu' n hn
  by_cases hh : N/3 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*N
  · let z := h.station n hh.1 hh.2
    refine ⟨fun w => clock₀.value N (z.raw w),?_⟩
    intro a b ha hb ht hslot w hw hy hx hd
    have hv : Visit W φ m B J V N M L n a b w :=
      ⟨hm,hl,hL,hu',ha,hb,ht,hslot,hw,hy,hx,hd⟩
    let x : StripPoint W φ m B J V N := ⟨n,w,M,L,a,b,hv⟩
    have h₀ := clock₀.near f.frame.positive (z.shot.rawStrip_near N (h.room hv z))
    refine ⟨(f.live_switch clock₀ h x).trans hu,h₀.continuousAt,fun hi => ⟨h₀,?_⟩⟩
    intro v hsm hw'
    have hq : Meter.LowRate ν₀ N z.modes w (direction (v.joint w)) (modePrice κ N) :=
      hr h x hv hi v hsm hw'
    have hz := clock₀.rate hq f.frame.positive hu
    exact hz
  refine ⟨fun _ => 0,?_⟩
  intro a b ha hb ht hslot w hw hy hx hd
  have hv : Visit W φ m B J V N M L n a b w := ⟨hm,hl,hL,hu',ha,hb,ht,hslot,hw,hy,hx,hd⟩
  exact (hh (hv.scale_range h.large)).elim


theorem local_to_allowance (hk : 0 < κ) :
    ∀ᶠ N in atTop, localPrice κ N ≤ allowance κ N := by
  filter_upwards [local_budget hk 0,eventually_ge_atTop (1:ℝ)] with N h hn
  have hh := h (L:=2*N) (M:=N) (k:=0) (by linarith) (by linarith) (by linarith) (by simp)
  have he := le_mul_of_one_le_left (show 0 ≤ localPrice κ N from (Real.exp_pos _).le) hn
  rw [Nat.cast_zero,zero_mul,add_zero,show -N - -(2*N) = N by ring] at hh
  exact he.trans hh

def LiveSides (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V γ K δ κ : ℝ) (clock₀ : Meter.ClockExtension) : Prop :=
  ∀ D > (0:ℝ), ∀ᶠ j in atTop, ∀ h : StripRange W φ m B J γ (scale j),
    MeasuredSide W φ m B J V (h.live clock₀) j D K (scale j) δ (allowance κ (scale j)) ∧
    MeasuredSide W φ m B J V (h.live clock₀) (j+1) D K (scale j) δ (allowance κ (scale j))

theorem LiveSides.intervals {clock₀ : Meter.ClockExtension}
    (h : LiveSides W φ m B J V γ K δ κ clock₀)
    (hg : ∀ᶠ N in atTop, StripRange W φ m B J γ N) (hk : 0 < κ)
    (hm : ∀ᶠ N in atTop, MassComparison W φ m B J V γ N U κ)
    (hr : ∀ᶠ N in atTop, VisitRates W φ m B J V γ N r κ) :
    IntervalTests W φ m B J V r K δ κ := by
  intro D' hd'
  filter_upwards [h D' hd',scale_tendsto.eventually hg,
    scale_tendsto.eventually hm,scale_tendsto.eventually hr,
    scale_tendsto.eventually (local_span (W:=W) (φ:=φ) (B:=B) (J:=J) (V:=V) m r hk),
    scale_tendsto.eventually (local_to_allowance hk),scale_tendsto.eventually (mode_budget hk clock₀.C)]
    with j h₁ h₂ h₄ h₅ h₆ h₇ h₈
  obtain ⟨hl,hu⟩ := h₁ h₂
  refine ⟨h₂.live clock₀,h₆ (h₄.live_local clock₀ h₂ h₅ h₈),hl,hu,?_⟩
  intro i hi hj x y hx hy
  exact (h₄.live_initial clock₀ h₂ hi hj x y hx hy).trans (h₈.trans h₇)

end Batch
end Critical.Shield.Method.Vary
