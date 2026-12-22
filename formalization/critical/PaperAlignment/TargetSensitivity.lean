import PaperAlignment.TargetSeparation

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetSensitivityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


variable {u : ℝ} {a : Course (Space Ω) m} {x : State}

def ScaledMassResponse (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L,
    ∀ x : State, ∀ d e u y : ℝ, |u| < R → |y| < R →
    Trajectory.Body.Safe β J L (d,x.2) →
    MeanPath.Interior (v.sample (d,x.2)) P R u → Inside L (e,x.2) →
    MeanPath.Interior (v.sample (e,x.2)) P R y →
    (Gauge.massRate β L) * |d-e| ≤ |u-y|

theorem Region.response_bound (w : v.Region J R A (Chord.allowance L) T) (ha : 5*R ≤ A)
    {norms : Collar.normalized m} (hr : v.Responds norms J R)
    (x : State) (d e u y : ℝ) (hu : |u| < R) (hy : |y| < R)
    (hs : Trajectory.Body.Safe β J L (d,x.2)) (hi : MeanPath.Interior (v.sample (d,x.2)) P R u)
    (he : Inside L (e,x.2)) (hj : MeanPath.Interior (v.sample (e,x.2)) P R y) :
    (Gauge.massRate β L) * |d-e| ≤ |u-y| := by
  let p : State := (d,x.2)
  have he₀ := Chord.safe_ends hs hs v.pos
  obtain ⟨C,hC⟩ := w.chord_slope he₀ norms (w.chord_filtered he₀ ha hr)
  have h₀ : 0 < clock p := lt_of_lt_of_le (by have := v.pos; positivity)
    (clock_range w.small v.pos hs.clock).1
  have ha₀ (s : ℝ) : Chord.atMass p p (0,s) = (s,x.2) :=
    Chord.curve_left h₀ (Chord.safe_positive hs)
  have hd : d ∈ Ioo (low L T) (high L T) := w.target_interval hs.toInside hs.small hi
  have he' : e ∈ Ioo (low L T) (high L T) := w.target_interval he hs.small hj
  have ht := w.chord_separation he₀ hC (left_mem_Icc.mpr zero_le_one) hd he'
  have hu₀ : v.stopped R A (d,x.2) = u := target_reading hi hu ha
  have hy₀ : v.stopped R A (e,x.2) = y := target_reading hj hy ha
  change |v.stopped R A (Chord.atMass p p (0,d))| < R →
         |v.stopped R A (Chord.atMass p p (0,e))| < R →
    (Gauge.massRate β L) * |d-e| ≤
      |v.stopped R A (Chord.atMass p p (0,d)) - v.stopped R A (Chord.atMass p p (0,e))| at ht
  rw [ha₀,ha₀,hu₀,hy₀] at ht
  exact ht hu hy

theorem scaled_mass_response (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (norms : Collar.normalized m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ 2*β)
    (hu : β ≤ 1/100000000)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B) :
    ScaledMassResponse W φ m B := by
  filter_upwards [response W φ m d norms hh hb hδ hu
    FixedMass.talenti_sharp_sobolev_four hc hc',eventually_gt_atTop (0:ℝ)] with R hR hr
  obtain ⟨T,ht⟩ := (eventually_gt_atTop (massPrice φ B R*(2*Real.pi)^2)).exists
  filter_upwards [hR,eventually_gt_atTop T] with J ⟨A,h₀,hA⟩ hJ
  have he := Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))
  filter_upwards [hA,he,eventually_ge_atTop (65536:ℝ),eventually_ge_atTop T] with L hl he hn hT
  intro v
  obtain ⟨hw,_⟩ := Chord.large_window hn hT
  have hp : 0 ≤ massPrice φ B R := by unfold massPrice massLimit; positivity
  have w : v.Region J R A (Chord.allowance L) T :=
    ⟨(hl v).1,hw,hp,ht,hJ,by linarith only [hu],he⟩
  exact w.response_bound h₀ (hl v).2

end Gauge
end Critical.Shield.Method.Vary
