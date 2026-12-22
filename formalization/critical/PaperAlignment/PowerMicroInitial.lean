import PaperAlignment.PowerMicroSquared
import Critical.AlarmMassNoise
import Critical.ContactSeedNoise

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Tangent.Even
open private clamp_abs from Critical.AlarmMassNoise
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem firstMoment (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (i : Cutoff) {n : ℕ} (hn : n ≠ 0)
    (hB : 0 ≤ B) {D : ℝ} (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (x : UnitTorus) :
    Bound ν₀ (2*n) (fun z => clampedPotential B i.strength i.ε
      (φ.sample (Seed.copy W 0) i.ε z) x)
      (|FixedMass.coupling i.strength i.ε| *(Real.sqrt (2*n)*(D/i.ε^2))) := by
  let f := initialNoiseTest φ i.positive x
  let V := Seed.copy W 0
  have hh : 2*n ≠ 0 := by omega
  have hB' : Bound ν₀ (2*n) (V.evaluate f) (Real.sqrt (2*n)*‖f‖) := by
    refine Bound.of_moment hh (by positivity)
      (V.measurable_evaluate _).aestronglyMeasurable ?_ ?_
    · simpa only [Real.norm_eq_abs] using V.integrable_even_abs f n
    · simpa only [Real.norm_eq_abs] using whiteNoise_terminal_even_abs_moment_le V f n
  have hb := hB'.mono (mul_le_mul_of_nonneg_left (hd x) (Real.sqrt_nonneg _))
  have hm := (Source.Boot.clamp_cont i B).measurable.comp (φ.measurable_sample V i.ε)
  refine hb.weighted (abs_nonneg _) ((show Continuous (fun u : C(UnitTorus,ℂ) => u x) from continuous_id.eval continuous_const).measurable.comp hm).aestronglyMeasurable ?_
  filter_upwards [φ.sample_ae V i.positive x] with z hz
  change φ.sample (Seed.copy W 0) i.ε z x = ((V.evaluate f z):ℂ) at hz
  simp only [clampedPotential,ContinuousMap.coe_mk,hz,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,neg_div]
  simpa only [abs_mul] using clamp_abs (by positivity : 0 ≤ B/i.ε^2)
    (FixedMass.coupling i.strength i.ε * V.evaluate f z)

theorem initialBound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (i : Cutoff) {n : ℕ} (hn : n ≠ 0)
    (hB : 0 ≤ B) {D : ℝ} (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (c : ℝ) (u : UV) :
    Bound ν₀ (2*n) (fun z => torusMultiplication (clampedPotential B i.strength i.ε
      (φ.sample (Seed.copy W 0) i.ε z) - ContinuousMap.const UnitTorus (c:ℂ)) u)
      (‖u‖*(|FixedMass.coupling i.strength i.ε| *(Real.sqrt (2*n)*(D/i.ε^2))+ |c|)) := by
  have hm := (Source.Boot.clamp_cont i B).measurable.comp (φ.measurable_sample (Seed.copy W 0) i.ε)
  have hc : ‖(c:ℂ)‖ ≤ |c| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have hb := (firstMoment W φ i hn hB hd 0).pos
  refine multiplicationBound hn (add_nonneg hb (abs_nonneg _))
    (hm.stronglyMeasurable.sub stronglyMeasurable_const) ?_ u
  exact fun x => (firstMoment W φ i hn hB hd x).sub (Bound.constant hc) (by omega)
end Critical.Shield.Method.Vary.Gauge.Room
end
