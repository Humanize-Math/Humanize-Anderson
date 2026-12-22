import PaperAlignment.WaveAverageQread
import PaperAlignment.WaveAverageQdiag

/-! Diagonal variance and mean absolute deviation with the same
measurement and recorded matrices as fixed_orthwaves. -/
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

variable {B : ℝ}
include ha w hr hs

theorem gap_L2 (p : Grid 4) : MemLp (v.diagGap p) 2 μ₀ := by
  let m := ∫ ω, v.diagGap p ω ∂μ₀
  have hc : MemLp (fun ω => v.diagGap p ω - m) 4 μ₀ :=
    (w.field hs).four (v.adjusted_read ha w hr Q p) (difference_cont _ _).measurable
      (difference_bound _ _) (by positivity)
  have hh : MemLp (fun ω => (v.diagGap p ω - m)+m) 2 μ₀ :=
    (hc.mono_exponent (by norm_num : (2:ENNReal) ≤ 4)).add (memLp_const m)
  simpa only [sub_add_cancel] using hh

include hG
theorem fixed_diagwaves (p : Grid 4) (hw : y.S*(3/2*frequency p) ≤ 1/8)
    (hB : Weighted Q (w.centered Q) (Real.sqrt y.S) B) :
    ProbabilityTheory.variance (v.diagGap p) μ₀ ≤ fixedPrice p ^2 * y.S^2 * B := by
  let X := v.diagGap p
  let m := ∫ ω, X ω ∂μ₀
  let a := Waves.Kernel.difference p (ratioAt y p * w.undo p)
  let d := 1+(ratioAt y p * w.undo p)^2
  have ha' : Continuous a := difference_cont _ _
  have hx : Represents νₑ (w.centered Q) (fun ω => X ω - m) a :=
    v.adjusted_read ha w hr Q p
  have hc : MemLp (fun ω => X ω - m) 4 μ₀ :=
    (w.field hs).four hx ha'.measurable (difference_bound _ _) (by positivity)
  have hm : AEMeasurable X μ₀ := by
    simpa only [sub_add_cancel] using hc.aestronglyMeasurable.aemeasurable.add_const m
  have hu (z : Two) : ‖Stay.Source.EndpointKernel.two a a z‖ ≤ d*d := by
    rw [Stay.Source.EndpointKernel.two,norm_mul,Complex.norm_conj]
    exact mul_le_mul (difference_bound _ _ _) (difference_bound _ _ _) (norm_nonneg _)
      (by unfold d; positivity)
  have hb (z : Two) : ‖Stay.Source.EndpointKernel.two a a z‖ ≤
      fixedPrice p ^2 * y.S^2 * (1+Waves.Kernel.diameter z/Real.sqrt y.S)^4 := by
    rw [Stay.Source.EndpointKernel.two,norm_mul,Complex.norm_conj]
    have h₁ := v.adjusted_price ha hG w p hw z.1 (diameter_left z)
    refine (mul_le_mul h₁ (v.adjusted_price ha hG w p hw z.2 (diameter_right z)) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_
    ring
  have hj : Integrable (fun z => Stay.Source.EndpointKernel.two a a z * cov Q (w.centered Q) z) ρ₂ :=
    Waves.Kernel.weighted ((Complex.continuous_conj.measurable.comp
      (ha'.measurable.comp measurable_fst)).mul (ha'.measurable.comp measurable_snd)) hu
      (w.field hs).regular.covariance.integral_prod_right
  have h₂ := second_test (w.field hs).regular hx hx ha' ha' hu
  rw [ProbabilityTheory.variance_eq_integral hm]
  change (∫ ω, (X ω-m)^2 ∂μ₀) ≤ _
  simp_rw [sq (X _ - _)]
  rw [← Real.norm_of_nonneg (integral_nonneg (fun ω => mul_self_nonneg (X ω - m))),
    ← Complex.norm_real,h₂]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hj.norm (hB.integrable.const_mul (fixedPrice p ^2 * y.S^2)) ?_).trans ?_)
  · intro z
    dsimp only
    rw [norm_mul,massCost,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hB.bound (by positivity)

theorem fixed_abs {D b : ℝ} (p : Grid 4) (hw : y.S*(3/2*frequency p) ≤ 1/8)
    (hB : Weighted Q (w.centered Q) (Real.sqrt y.S) B)
    (hd : |(∫ ω, v.diagGap p ω ∂μ₀) - b| ≤ D) :
    (∫ ω, |v.diagGap p ω - b| ∂μ₀) ≤
      Real.sqrt (fixedPrice p ^2 * y.S^2 * B) + D :=
  (abs_cost (v.gap_L2 ha w hs hr p) hd).trans
    (add_le_add (Real.sqrt_le_sqrt (v.fixed_diagwaves ha hG w hs hr p hw hB)) le_rfl)

end Reference
end Critical.Shield.Reset
end
