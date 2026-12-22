import PaperAlignment.WaveAverageAdjust

/-! Quadratic gain for each of the two test slots at identity measurement. -/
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
local notation "ρ₂" => (Contact.endpointVolume.prod Contact.endpointVolume)
open Stay.Source.EndpointKernel
variable (ha : y.a.ω = matrixSymbol G₁) (hG : matrixCube G₁ (1/8))
  (w : Waves.Kernel.Width v.changed)
  (hs : Stay.Covariant Q v.changed.unsmoothed)
  (hr : ∀ ω, PreservesReal (v.changed.field ω))

def fixedPrice (p : Grid 4) :=
  12*(3/2*frequency p) + 2*(torusOperatorModeLipschitzConstant p : ℝ)^2

include ha hG

theorem adjusted_price (p : Grid 4) (hw : y.S*(3/2*frequency p) ≤ 1/8)
    (z : Edge) {D : ℝ} (hd : dist z.1 z.2 ≤ D) :
    ‖Waves.Kernel.difference p (ratioAt y p * w.undo p) z‖ ≤ fixedPrice p * y.S * (1+D/Real.sqrt y.S)^2 := by
  let L : ℝ := torusOperatorModeLipschitzConstant p
  let u := ratioAt y p * w.undo p
  have hp := y.positive
  have hf : 0 ≤ frequency p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ D := dist_nonneg.trans hd
  have hm := Real.sq_sqrt hp.le
  have hc : y.S ≤ y.S * (1+D/Real.sqrt y.S)^2 :=
    le_mul_of_one_le_right hp.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hb : dist z.1 z.2 ^2 ≤ y.S * (1+D/Real.sqrt y.S)^2 := by
    conv_rhs => lhs;rw [← hm]
    rw [← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
    exact pow_le_pow_left₀ dist_nonneg (hd.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) 2
  have ht := (lipschitzWith_torusOperatorModeFn p).dist_le_mul z.1 z.2
  rw [dist_eq_norm] at ht
  have hg : ‖mode p z.1 - mode p z.2‖^2 ≤
      L^2 * (y.S * (1+D/Real.sqrt y.S)^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hh := v.adjusted_budget ha hG w p le_rfl hw
  have hu : u^2 ≤ 4 := by
    have hu' : |u| ≤ 2 := hh.1
    nlinarith only [sq_abs u,pow_le_pow_left₀ (abs_nonneg _) hu' 2]
  rw [Waves.Kernel.difference,Complex.norm_real,Real.norm_eq_abs]
  rw [show 1-(ratioAt y p * w.undo p)^2*testPhase p z =
      -(u^2-1) + u^2 * (‖mode p z.1 - mode p z.2‖^2/2) by unfold testPhase u;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ u^2 * (‖mode p z.1 - mode p z.2‖^2/2))]
  refine (add_le_add hh.2 (mul_le_mul hu (div_le_div_of_nonneg_right hg
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by norm_num))).trans ?_
  change _ ≤ (12*(3/2*frequency p) + 2*L^2) * y.S * (1+D/Real.sqrt y.S)^2
  linarith only [mul_le_mul_of_nonneg_right hc hf]


end Reference
end Critical.Shield.Reset
end
