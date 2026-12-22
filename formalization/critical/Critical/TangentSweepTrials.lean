import Critical.TangentThermalPresound
import Critical.TangentFlowPulseCollector
import Critical.TangentSweepTrial
import Critical.MeterSensorCandidate
import Critical.MeterSensorSignals

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepTrialsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
open Tangent.Match
open Alarm.Selection

open TwoLoop.Return.Difference


theorem SensorSetup.sweep_trials {u : ℝ} (hset : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m) (hnorm : Collar.normalized m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hscreen : Screens W φ m 2 B (crudePrice m+13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧
    ∀ᶠ C in atTop, ∀ θ M c F : ℝ, θ ≤ 1/5000000000 → 0 < c → 0 ≤ F →
    ∀ r : ℕ, 2 ≤ θ*r → ∀ᶠ N in atTop,
    ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.SafeCost → d.Certified → d.Pulses → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {a b : ℝ},
      Matched (d.physicalReadings.m 0) (d.physicalReadings.b 0) C
        (leading w.2.1) N w.2.1.2.1 a b →
      |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1)^2 →
      d.SlotTrials n r h hg hq a b c F → d.SweepTrial h hg hq a b := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  obtain ⟨_,hcontrol⟩ := under_control W φ m B family.profiles
  have hwidth : SensorLayout W φ m B :=
    ⟨K,(le_max_right _ _).trans hset.width,hset.localized⟩
  have hplate := plate_prices W φ m hB family le_rfl hset.deep hT hh hδ hβ hgauge
    (sensor_jets W φ m B) hwidth
  have hroom := sound_room W φ m hB family le_rfl hset.earlier hT hh hδ hβ hgauge
  have hstrong := strong_safe family hh hB hset.half hδ hβ hT hgauge hscreen
  filter_upwards [hplate,hroom,hstrong,eventually_gt_atTop 0] with R hplate hroom hstrong hR
  have hco := Room.collected W φ m hB family hT hh
    (by linarith only [q.beta,hδ]) hβ hgauge hR
  filter_upwards [hplate,hroom,hstrong,hco] with J hplate hroom hstrong hco
  obtain ⟨n,hn,hsound⟩ := hroom
  obtain ⟨D₀,c₀,hD,hc₀,he⟩ := hco
  obtain ⟨D,_,hD'⟩ := flight_rates W φ m family.profiles B J hβ
  refine ⟨n,hn,?_⟩
  filter_upwards [eventually_ge_atTop C₀,eventually_ge_atTop 24,
    eventually_ge_atTop Reading.charge,eventually_ge_atTop D] with C hC₀ hC hcharge hd
  have hslope := slope_ready W φ m J hβ hC (h₀ C hC₀ J) hstrong family.profiles
  intro θ M c F hθ hc hF r hr
  obtain ⟨A₀,hA⟩ := eventually_atTop.mp (hplate.and ((hsound r).and (switch_ready W φ m B)))
  filter_upwards [eventually_ge_atTop A₀,hstrong,hslope,hD' hd,he,hcontrol,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    strip_prices W φ m B J C hnorm (by linarith only [hh]) n r,
    slot_prices W φ m B hnorm hh n r θ M,hot_prices W φ m hB family.profiles n r θ M,
    pulseRoom W φ m B,rotates W φ m B family.profiles,eventually_room,late_mixed R,
    inRange q B (lt_min hc hc₀) (hF.trans (le_max_left F D₀))]
    with N hN hstrong hslope hflight he hcontrol hlog hstrip hslot hhot hroom hrot hpt hlate hx
  intro A w s d hs hcert hp hw hy h hg hq a b hf ha ht
  obtain ⟨hp',hs',hr'⟩ := hA A (hN.trans d.fit.low)
  exact d.sweep_trial (by linarith only [hC]) hθ hr hw hy h hg hq hf ha
    hstrip (hslot d) (hhot d) hs hcert hp (hs' d hw hy) (hp' d hw hy) he hD hlog hroom hrot
    (hr' s) family.moving (hcontrol d hw.1 hg hq).1 hlate hpt hcharge
    (hx (by linarith only [hθ])) (hflight hstrong) hslope ht

end Board
end Gauge
end Critical.Shield.Method.Vary
