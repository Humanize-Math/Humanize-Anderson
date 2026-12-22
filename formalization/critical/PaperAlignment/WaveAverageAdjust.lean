import PaperAlignment.WaveAverageElements
import Critical.ContactEighthState
import PaperAlignment.WaveAveragePhysical
import PaperAlignment.WaveAverageDiameter

/-! Wave estimates with fixed identity measurement at a changed
reference and the old kinetic matrix in the smoothing kernel. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Trajectory.FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
open Waves Waves.Kernel
namespace Reference

open LinearFlow LinearFlow.Meter
variable {G₁ : KineticMatrix} {n : ℕ} (v : Reference y)
local notation "e₀" => torusOperatorMode 1

variable {Q : ProbabilityMeasure (Space Ω)}
local notation "μ₀" => (Q : Measure (Space Ω))
local notation "νₑ" => Contact.endpointVolume
open Stay.Source.EndpointKernel

def fixedVariance (Q : ProbabilityMeasure (Space Ω)) :=
  ProbabilityTheory.variance (v.measureAt 1 0) (Q : Measure (Space Ω))

theorem fixed_variance (ha : y.a.ω = matrixSymbol G₁) (Q : ProbabilityMeasure (Space Ω)) :
    v.fixedVariance Q = bStar v.changed Q := by
  rw [fixedVariance,v.actual_zero ha]
  have hi : Measurable (Waves.Kernel.U v.changed 0) :=
    Complex.continuous_re.measurable.comp
      ((innerSL ℂ (e₀ 0)).measurable.comp (v.changed.field_meas (e₀ 0)))
  rw [ProbabilityTheory.variance_eq_integral hi.aemeasurable]
  rfl

variable (ha : y.a.ω = matrixSymbol G₁) (hG : matrixCube G₁ (1/8))
  (w : Waves.Kernel.Width v.changed)
  (hs : Stay.Covariant Q v.changed.unsmoothed)
  (hr : ∀ ω, PreservesReal (v.changed.field ω))
include ha hG

theorem box_budget (hw : y.S * energyBox n ≤ 1/8) (k : WaveIndex n) :
    |ratioAt y (momentum k)*w.undo (momentum k)| ≤ 2 ∧
    |(ratioAt y (momentum k)*w.undo (momentum k))^2 - 1| ≤ 12*y.S*energyBox n := by
  refine v.adjusted_budget ha hG w _ ?_ hw
  unfold energyBox
  linarith only [momentum_energy k]

include hs hr
theorem fixed_wave_read (hw : y.S * energyBox n ≤ 1/8) (k : WaveIndex n) :
    Represents νₑ (w.centered Q) (v.offAt (momentum k))
      (legTest k (ratioAt y (momentum k)*w.undo (momentum k))) := by
  have ht : w.t*energyBox n ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right w.upper (show 0 ≤ energyBox n by unfold energyBox; positivity)).trans
      (hw.trans (by norm_num))
  intro ω
  rw [v.actual_wave ha,Complex.ofReal_mul,w.wave_read hr hs k (w.undo_wave ht k).1 ω,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [legTest,Complex.ofReal_mul,mul_assoc]

def boxBias (y : Contact (Space Ω) β) (n : ℕ) :=
  Waves.Kernel.loss n (Real.sqrt y.S) (12*y.S*energyBox n)

omit ha hG hs hr in
theorem box_bias (n : ℕ) : boxBias y n = 416*Real.pi^2*(n:ℝ)^2*y.S := by
  rw [boxBias,Waves.Kernel.loss,Real.sq_sqrt y.positive.le,energyBox]
  ring

theorem fixed_orthwaves {B C : ℝ} (hw : y.S * energyBox n ≤ 1/8)
    (hB : Weighted Q (w.centered Q) (Real.sqrt y.S) B)
    (hC : connectedPrice Q (w.centered Q) ≤ C) :
    WaveMoments μ₀ (fun k : WaveIndex n => v.offAt (momentum k))
      (v.fixedVariance Q) (v.fixedVariance Q + boxBias y n * B)
      (C*4^4) (boxBias y n * B) := by
  rw [v.fixed_variance ha Q]
  exact (w.field hs).waveMoments (hB.pair (Real.sqrt_pos.mpr y.positive)) hC
    (v.fixed_wave_read ha hG w hs hr hw) (w.zero_read hr Q)
    (fun k => (v.box_budget ha hG w hw k).1) (fun k => (v.box_budget ha hG w hw k).2)

theorem fixed_scaled {A B C D E : ℝ} (hw : y.S * energyBox n ≤ 1/8)
    (hB : Weighted Q (w.centered Q) (Real.sqrt y.S) B)
    (hC : connectedPrice Q (w.centered Q) ≤ C)
    (hA : v.fixedVariance Q + boxBias y n * B ≤ A/(n:ℝ))
    (hE : C * 4^4 ≤ E/(n:ℝ)^6) (hD : boxBias y n * B ≤ D/(n:ℝ)^3) :
    ScaledMoments μ₀ (fun k : WaveIndex n => v.offAt (momentum k)) (v.fixedVariance Q) A E D :=
  moments_scaled (v.fixed_orthwaves ha hG w hs hr hw hB hC) hA hE hD

end Reference
end Critical.Shield.Reset
end
