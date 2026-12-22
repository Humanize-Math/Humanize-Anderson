import Critical.TransitArcSensorSafe
import Critical.ScoreHeatAligned

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTwoSafeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {H T D : ℝ} {a : Course (Space Ω) m}
namespace Gauge
open Trajectory.Body.Link


variable {x : State} {g : Gauge W φ m B N} {β' J' : ℝ}


open Alarm.Selection
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


def SensorWindows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ A A' : ℝ, 5*R ≤ A → 5*R ≤ A' →
    ∀ᶠ J in atTop, ∀ᶠ j in atTop, SensorSafe W φ m B R T A J (scale j) ∧
      SensorSafe W φ m.half B R T A' J (scale (j+1))

theorem sensor_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hu : β ≤ 1/100000000) (hδ : q.δ ≤ β)
    (hT : TalentiSharpSobolev4) : SensorWindows W φ m B := by
  obtain ⟨K,hK,hm,hk⟩ := capacity_half q.beta hu
  have hk' : 8*(10*q.half.setup.δ)*K < 1/100 := by
    have h := mul_le_mul_of_nonneg_right
      (by linarith only [hδ] : 8*(10*q.δ) ≤ 8*(10*β)) (zero_le_one.trans hK)
    change 8*(10*q.δ)*K < 1/100
    unfold Critical.Shield.Frozen.margin at hk
    linarith only [hk,h]
  obtain ⟨C,hC,hc,hc'⟩ := alarm_budget q.beta hu
  have hc'' : 8*(10*q.setup.δ)*C < 1/100 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by
      change 8*(10*q.δ) ≤ 8*(10*β)
      linarith only [hδ])
      (zero_le_one.trans hC)) hc'
  have he : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  filter_upwards [sensor_safe W φ d hh hb (by linarith only [hu]) hT hC hc hc'',
    sensor_safe W φ d.half hh hb (by linarith only [hu]) hT hK hm hk'] with R hl hr
  filter_upwards [hl,hr] with T ht ht' A A' ha ha'
  filter_upwards [ht A ha,ht' A' ha'] with J h₁ h₂
  exact (scale_tendsto.eventually h₁).and (he.eventually h₂)

theorem heat_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {α b : ℝ} (p : Parameters α b β) (hb : 0 < B)
    (hT : TalentiSharpSobolev4) (l : Direct.List) (n : ℕ) :
    SensorWindows W φ (p.heatCandidate φ W B l n) B :=
  sensor_windows W φ (Alarm.Selection.family (p.heatWidth_nonneg φ W B) l n
    (p.heatScheme φ W B)) (show (103:ℝ) < 104 by norm_num) hb p.tiny
    (half_le_self p.positive.le) hT

end Gauge
end Critical.Shield.Method.Vary
