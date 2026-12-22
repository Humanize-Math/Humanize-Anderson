import Critical.TransitArcSensorPairs
import Critical.TransitArcVisitRates
import Critical.TransitArcStripTests

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcEndpointTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {J' : ℝ} {x y : State} {g : Gauge W φ e₁ B M}


namespace MassComparison

variable (f : MassComparison W φ m B J V γ N U κ)
    (hf : CanonicalBand W φ m B J V γ N D)
    (hd : BandSize D κ N) (h : StripRange W φ m B J γ N)
include f hf hd

theorem actual_range (x : Point) :
    h.raw x ∈ interior (Meter.box D) := by
  have hr := hf x.window x.gate (h.nominal _ x.window)
  have he := f.frame.switch h (f.change h) x
  exact he.interior_band f.frame.positive hd.range hr

theorem endpoint (hc : SensorSafe W φ e₁ B R T A J' M)
    (hb : d.s.β/2 ≤ γ₁)
    (hp : SensorPairs W φ m B J V γ N g J' R (modePrice κ N/3))
    (x : Point) (he : -x.w.1 = M) :
    EndpointChange h g R T A D (modePrice κ N) x := by
  subst M
  obtain ⟨hr,hs⟩ := sensor_pair_change hc hb hf hp hd
    (by linarith only [h.large]) x.window x.gate (h.nominal _ x.window)
  refine ⟨hr,Meter.LowChange.combine f.frame.positive.le
    (f.frame.switch h (f.change h) x) hs ?_⟩
  have he' : 0 < modePrice κ N := Real.exp_pos _
  linarith only [he']

end MassComparison

theorem measurements_of_pairs
    (f : MassComparison W φ m B J V γ (scale j) U κ)
    (hd : BandSize D κ (scale j)) (hb : d.s.β ≤ γ)
    (hf : CanonicalBand W φ m B J V γ (scale j) D)
    (hv : VisitRates W φ m B J V γ (scale j) r κ)
    (hc : SensorSafe W φ e B R T A J' (scale j))
    (hc' : SensorSafe W φ e.half B R T A' J' (scale (j+1)))
    {g : Gauge W φ e B (scale j)} {g' : Gauge W φ e.half B (scale (j+1))}
    (hp : SensorPairs W φ m B J V γ (scale j) g J' R (modePrice κ (scale j)/3))
    (hp' : SensorPairs W φ m B J V γ (scale j) g' J' R (modePrice κ (scale j)/3))
    (h : StripRange W φ m B J γ (scale j)) :
    StripMeasurements h V r g g' R T A A' D (modePrice κ (scale j)) :=
  ⟨f.pairs (f.actual_range hf hd h),
    f.endpoint hf hd h hc (by linarith only [hb,s.beta]) hp,
    f.endpoint hf hd h hc' (by linarith only [hb]) hp',hv h⟩

end Batch
end Critical.Shield.Method.Vary
