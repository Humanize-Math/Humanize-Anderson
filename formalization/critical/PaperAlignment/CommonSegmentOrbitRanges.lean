import PaperAlignment.CommonSegmentRotationRange
import PaperAlignment.CommonSegmentAdaptive
import PaperAlignment.CommonSegmentBundle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentOrbitRangesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M}


theorem orbit_ranges
    (hw : Batch.AdaptiveWindows W φ m B R ξ) (family : Family m)
    (hb : β ≤ 1/100000000) (hB : 0 < B) (hR : 0 ≤ R) (hd : δ < 1/200) (hd₀ : 0 ≤ δ)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) :
    ∀ᶠ J in atTop, ∀ C ≥ (0:ℝ), ∀ᶠ N in atTop, ∀ {M : ℝ}, N ≤ M → M ≤ 2*N →
      ∀ g : Gauge W φ m B M, Nonempty (OrbitRange g (-N/100) N J R δ ξ C) := by
  have hp := q.beta
  have hheat : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨a₀,ha₀,hready⟩ := Room.motion_ready W φ m family.profiles B hξ
    (by linarith only [hξ'])
  obtain ⟨a₁,ha₁,hmean⟩ := Meter.mean_windows (half_pos hp) hheat hξ hξ' hd
  obtain ⟨a₂,ha₂,hsig⟩ := Meter.signal_windows (half_pos hp) hheat hξ hξ' hd
  obtain ⟨β₀,hβ₀,href⟩ := Meter.reference_windows (half_pos hp) hheat
  filter_upwards [hw,rotation_ranges W φ m family hb hB hR hd hd₀,
    Room.span_columns W φ m family hB FixedMass.talenti_sharp_sobolev_four R hξ]
    with J h₀ hrot hsp C hC
  obtain ⟨C₀,Z₀,θ₁,rates,hreplay⟩ := replay_windows W φ m B J
  obtain ⟨M₀,hrp⟩ := eventually_atTop.mp hreplay
  obtain ⟨α₀,hα₀,hcols⟩ := hsp
  obtain ⟨C₁,α₁,f,K₀,hf₁,hf₂,hC₁,hα₁,hk,hK₀,h₁⟩ :=
    h₀ C hC (min β₀ (min α₀ (min a₀ (min a₁ a₂))))
      (lt_min hβ₀ (lt_min hα₀ (lt_min ha₀ (lt_min ha₁ ha₂))))
  obtain ⟨H,P₀,V₀,hrotate⟩ := hrot (C:=C) (A₀:=106) hf₁ hf₂ hC₁ hK₀ (by norm_num)
  have hmin := hk.trans (min_le_right _ _)
  have hmin' := hmin.trans (min_le_right _ _)
  have hmin'' := hmin'.trans (min_le_right _ _)
  have had := Meter.MeanWindow.adaptive (β:=β/2) (B:=heatCost) (δ:=δ)
    (show 0 ≤ C₁ by linarith only [hC₁]) hα₁ hξ (show 0 < ξ/100000 by positivity)
    (by linarith only [hξ])
  have hsad := Meter.SignalWindow.segment_adaptive (β:=β/2) (B:=heatCost) (δ:=δ)
    hα₁ hξ (show 0 < ξ/100000 by positivity) (by linarith only [hξ])
  filter_upwards [h₁,hrotate,eventually_ge_atTop M₀,eventually_ge_atTop (1:ℝ),
    hcols α₁ hα₁ (hmin.trans (min_le_left _ _)) C₁ hC₁,
    hready α₁ hα₁ (hmin'.trans (min_le_left _ _)) C₁ hC₁,
    hmean α₁ hα₁ (hmin''.trans (min_le_left _ _)) C₁ hC₁,
    hsig α₁ hα₁ (hmin''.trans (min_le_right _ _)),href,had,hsad]
    with N hs hr hM hN hcols₀ hready₀ hmean₀ hsig₀ hr₀ hm₀ hs₀ M hl hu g
  have hn := zero_lt_one.trans_le hN
  have hy : -M/100 ≤ -N/100 := by linarith only [hl]
  have hy' : -N/100 ≤ -(2*β)*M := by
    linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,hu,hn]
  have hl₀ : α₁/N^(ξ/100000) ≤ α₁ :=
    div_le_self hα₁.le (Real.one_le_rpow hN (by positivity))
  exact ⟨⟨f,C₁,K₀,106,H,P₀,V₀,_,β₀,hr hl,hs hl hu g hy hy',
    ⟨C₀,Z₀,θ₁,rates,hrp M (hM.trans hl) g⟩,
    Room.SpanColumns.decrease hcols₀ hN hl₀,
    Room.MotionReady.decrease hready₀ (by positivity) hl₀,hm₀ hmean₀,hr₀,hs₀ hsig₀,
    hl₀.trans (hk.trans (min_le_left _ _)),by linarith only [hC₁]⟩⟩

#print axioms orbit_ranges
end Gauge
end Critical.Shield.Method.Vary
