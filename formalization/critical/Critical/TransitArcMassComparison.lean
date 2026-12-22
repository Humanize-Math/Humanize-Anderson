import Critical.TransitArcMassRoute
import Critical.TransitArcHalfSwitch
import Critical.TransitArcMassCalibration

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcMassLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



structure MassComparison (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V γ N R κ : ℝ) : Prop where
  frame : MassFrame W φ m B J V γ N R κ
  route : MassRoute W φ m B J V γ N κ
  change : ∀ h : StripRange W φ m B J γ N, SwitchChange h V (modePrice κ N/3)

theorem MassComparison.overlap (f : MassComparison W φ m B J V γ N R κ)
    (h : StripRange W φ m B J γ N)
    (x y : Point) (ht : x.w.1 = y.w.1) (he : x.w.2.1.2 = y.w.2.1.2) :
    Meter.LowChange ν₀ N (h.modes x) (h.modes y) (modePrice κ N) := by
  have hxy := f.route.at_time h x.window y.window x.gate y.gate (congrArg Neg.neg ht) he
  have hn := f.frame.positive.le
  exact Meter.LowChange.combine hn (f.frame.switch h (f.change h) x)
    (Meter.LowChange.combine hn hxy (f.frame.switch h (f.change h) y).symm le_rfl) (by linarith)

theorem MassComparison.pairs (f : MassComparison W φ m B J V γ N R κ)
    (hr : ∀ x : Point, h.raw x ∈ interior (Meter.box D)) :
    StripPairs h V D (modePrice κ N) :=
  ⟨hr,fun x y _ ht he _ => f.overlap h x y ht he,
    fun x y _ _ ht he => f.overlap h x y ht he⟩

end Batch
end Critical.Shield.Method.Vary

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary





variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)


variable {φ W d s m e}
open Alarm.Selection



variable [StandardBorelSpace Ω] [Nonempty Ω]
open Method.Vary.Batch

theorem Calibrated.mass_comparisons {H : ℝ} (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) (hβ : 2*d.s.β ≤ 1/100000000)
    (h : Alarm.OffBall.Clipping W φ H B) (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (h₃ : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (h₄ : SeedRange φ (Seed.copy W 0) (2*d.s.β) 2 B)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half+2) (B/2))
    (hp : Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13))
    (hb : 40*d.s.β ≤ κ) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) (hu : γ ≤ 1/1000) (V : ℝ) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, MassComparison W φ m B J V γ N R κ := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have ht : d.s.β ≤ 1/100000000 := by linarith only [s.beta,hβ]
  have hs : 8*d.s.β ≤ γ := by linarith only [hb,hk,hk']
  have hu' : γ ≤ 1/4 := by linarith only [hu]
  have hγ : 0 < γ := by linarith only [hk,hk']
  have hg := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    exact (half_le_self s.beta.le).trans hc.step) h₃
  filter_upwards [hc.mass_intervals hB hT hβ h h₁ h₂ h₃ h₄ V,
    Gauge.half_cores g hh hB hc.gap.le ht hT hp,
    Gauge.half_switches g hh hB hc.step hc.gap.le ht hT h₁ h₃
      (show 4*(d.s.β/2) ≤ γ by linarith only [hs,s.beta]) hu] with R hm hr hw
  filter_upwards [hm,hr,hw,eventually_gt_atTop (0:ℝ)] with J hm hr hw hj
  filter_upwards [mass_frames m hg hr hm hclip hj hs hu' hb hk
      (by linarith only [hk,hk',hu]),
    mass_routes hg hw.2.2 hb hk hk' hu V,
    nominal_changes hw.1 hγ hu' hk hk' (400/(d.s.β/2)) V,hw.2.1] with N hf ht' hn hp'
  exact ⟨hf,ht' hf,hn hf hp'⟩

end Critical.Trajectory.Chart
