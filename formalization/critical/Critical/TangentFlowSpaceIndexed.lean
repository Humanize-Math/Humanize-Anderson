import Critical.TangentFlowSpaceCompensated
import Critical.TangentFlowSpaceColumns

/-! Calibration leaves the tested symbol and its velocity unchanged. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}


namespace MotionData
variable {d : MotionData g U} {v : (ℕ → Ω) → Operator} {F G : (ℕ → Ω) → ℂ} {D E : (ℕ → Ω) → Operator →L[ℝ] ℂ}

open Cubic (Channels meanSource d2)
open Cubic.Warm
open Alarm.Mass (radiusTime)
variable {X Y : Channels (ℕ → Ω)} {c : ℂ} {a : RealAxis.HeatSymbol} {t C : ℝ} 

def AtBands (P : ProbabilityMeasure Ω) (U v : (ℕ → Ω) → Operator)
    (c : ℂ) (X Y : Channels (ℕ → Ω)) :=
  ∀ i j, Compensated (P:=P) U v c (X i j) (Y i j)

namespace AtBands
variable (h : AtBands P U v c X Y) (ht : d.Transports v)
include h

theorem balanced (hb : Cubic.Balanced ν₀ X) : Cubic.Balanced ν₀ Y := by
  constructor
  · intro i j hij
    rw [← (h i j).value]
    exact hb.one i j hij
  · intro i j k l hij
    rw [← (h i j).value,← (h k l).value]
    exact hb.two i j k l hij
  · intro i j k l p q hij
    rw [← (h i j).value,← (h k l).value,← (h p q).value]
    exact hb.three i j k l p q hij

include ht

theorem signal (i j : Grid 4) : meanSource ν₀ X i j = meanSource ν₀ Y i j := by
  rw [meanSource,meanSource,(h i j).second ht (h j i),(h i i).value,
    ((h i i).correct ht).2]

theorem priced (hb : Cubic.Balanced ν₀ X)
    (hs : ∀ k, Summable (fun l => Cubic.coeff a t l * meanSource ν₀ X k l))
    (hr : WashedPrice ν₀ Y t C) (k : Grid 4) :
    |Cubic.force ν₀ a t X k| ≤
      5184*C/radiusTime t*(1+radiusTime t*frequency k)^2 := by
  have he : meanSource ν₀ X = meanSource ν₀ Y :=
    funext fun i => funext (h.signal ht i)
  rw [he] at hs
  rw [Cubic.force,he]
  exact hr.raw (h.balanced hb) (fun i j => ((h i j).correct ht).1) hs k

theorem force (hb : Cubic.Balanced ν₀ X)
    (hs : ∀ k, Summable (fun l => Cubic.coeff a t l * meanSource ν₀ X k l))
    (hr : WashedPrice ν₀ Y t (C/4000257))
    {Z : Tap → Cubic.Slot (ℕ → Ω)} (hz : Cubic.Warm.Line ν₀ Z) (hv : bands Z = slots (radiusTime t) X)
    (hc : charge₂ ν₀ Z (radiusTime t) ≤ radiusTime t*(C/4000257))
    (hd : Cubic.Stencil (radiusTime t) (2048*(C/4000257))
      (smooth (radiusTime t) (fun k => (Cubic.disconnected ν₀ a t X k).re)))
    (hw : ∀ k, radiusTime t ≤ Cubic.weight (radiusTime t) k)
    (hu : radiusTime t ≤ 1) :
    Cubic.Variation (Cubic.force ν₀ a t X) (radiusTime t) (radiusTime t)
      (Cubic.pairCost (2048*C)) := by
  have he := duo_force hz hv hc hd hs hw
  have hp := Stay.traceMass_nonneg
  have hn : 0 ≤ C := by linarith only [hd.positive]
  have hc' : 5184*(C/4000257) ≤ Cubic.pairCost (2048*(C/4000257)) := by
    unfold Cubic.pairCost
    linarith only [hn,mul_nonneg hp hn]
  rw [show Cubic.pairCost (2048*C) = 4000257 * Cubic.pairCost (2048*(C/4000257)) by
    unfold Cubic.pairCost;ring]
  exact Cubic.Warm.restore he (Alarm.Mass.pos t) hu fun k => (h.priced ht hb hs hr k).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hc' (Alarm.Mass.pos t).le) (sq_nonneg _))

end AtBands

theorem Transports.charge_measurable (ht : d.Transports v) :
    AEStronglyMeasurable (fun z => sandwich (v z) (U z)) ν₀ := by
  obtain ⟨a,_,he⟩ := ht
  have hh : AEStronglyMeasurable ((d.inverse v).b.average (d.inverse v).ρ) ν₀ :=
    a.charts.measured.integral_prod_right'
  change AEStronglyMeasurable (charge (U:=U) v) ν₀
  rw [(d.inverse v).eq]
  exact (show Continuous (fun x : ((d.inverse v).H →L[ℝ] Operator) × (d.inverse v).H =>
    x.1 x.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (he.derivative.prodMk hh)

end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
