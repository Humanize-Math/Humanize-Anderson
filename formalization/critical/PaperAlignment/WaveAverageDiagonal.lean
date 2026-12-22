import PaperAlignment.WaveAverageRepresent

/-! Exact real cosine difference for a diagonal frequency. The
symmetrization here uses the pair p,-p and keeps the variance unchanged. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact Trajectory.FirstContact.Contact Modes Readout
open Stay RealAxis RealAxis.HeatSymbol
attribute [local instance] Critical.fourier_separable
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)

open Seed

def testPhase (p : Grid 4) (z : Edge) : ℝ :=
  1 - ‖mode p z.1 - mode p z.2‖^2 / 2

def difference (p : Grid 4) (u : ℝ) (z : Edge) : ℂ :=
  ((1-u^2*testPhase p z:ℝ):ℂ)

theorem phase_continuous (p : Grid 4) : Continuous (testPhase p) :=
  continuous_const.sub ((((mode_cont p).comp continuous_fst).sub
    ((mode_cont p).comp continuous_snd)).norm.pow 2 |>.div_const _)

theorem difference_cont (p : Grid 4) (u : ℝ) : Continuous (difference p u) :=
  Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul (phase_continuous p)))

theorem phase_signed (p : Grid 4) (z : Edge) :
    (testPhase p z:ℂ) = (1/2:ℂ) * (conj (mode p z.1)*mode p z.2 +
      conj (mode (-p) z.1)*mode (-p) z.2) := by
  rw [testPhase,← phase_formula (mode_norm p _) (mode_norm p _)]
  simp only [mode,torusOperatorModeFn_unit_neg,starRingEnd_self_apply]
  rw [add_comm]

theorem phase_small (p : Grid 4) (z : Edge) : |testPhase p z| ≤ 1 := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,phase_signed,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  simp only [norm_mul,Complex.norm_conj,mode_norm]
  norm_num

theorem difference_bound (p : Grid 4) (u : ℝ) (z : Edge) :
    ‖difference p u z‖ ≤ 1+u^2 := by
  rw [difference,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_one,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (phase_small p z))

theorem phase_integral (p : Grid 4) {g : Edge → ℂ} (hg : Integrable g νₑ) :
    (∫ z, (testPhase p z:ℂ)*g z ∂νₑ) =
    (1/2:ℂ) * ((∫ z, (conj (mode p z.1)*mode p z.2)*g z ∂νₑ) +
      (∫ z, (conj (mode (-p) z.1)*mode (-p) z.2)*g z ∂νₑ)) := by
  have hh (q : Grid 4) :
      Integrable (fun z => (conj (mode q z.1)*mode q z.2)*g z) νₑ :=
    weighted (m:=fun z : Edge => conj (mode q z.1)*mode q z.2)
      ((Complex.continuous_conj.measurable.comp
      ((mode_cont q).measurable.comp measurable_fst)).mul
      ((mode_cont q).measurable.comp measurable_snd)) (H:=1)
      (fun z => by rw [norm_mul,Complex.norm_conj,mode_norm,mode_norm,one_mul]) hg
  rw [← integral_add (hh p) (hh (-p)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [phase_signed]
  ring

namespace Width
variable {y} (w : Width y) (hr : ∀ ω, PreservesReal (y.field ω))
include hr

theorem phase_raw (p : Grid 4) (ω : Ω) :
    (∫ z, (testPhase p z:ℂ)*w.raw ω z ∂νₑ) =
    (w.multiplier p:ℂ)^2 * (U y p ω:ℂ) := by
  have he : torusOperatorKernelCoeff (y.field ω) (-p) (-p) =
      conj (torusOperatorKernelCoeff (y.field ω) p p) := by
    rw [torusOperatorKernelCoeff,torusOperatorKernelCoeff,← inner_unitTorusL2Conjugation,
      hr ω,unitTorusL2Conjugation_mode]
  have hu : torusOperatorKernelCoeff (y.field ω) p p +
      conj (torusOperatorKernelCoeff (y.field ω) p p) = 2 * (U y p ω:ℂ) := by
    rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rfl
  rw [phase_integral p (w.raw_sample ω),w.raw_fourier ω p p,w.raw_fourier ω (-p) (-p),
    w.multiplier_even,he,← mul_add,hu]
  ring

theorem difference_raw (p : Grid 4) :
    Represents νₑ w.raw (fun ω => U y 0 ω - U y p ω) (difference p (w.undo p)) := by
  intro ω
  have hi : Integrable (fun z => (testPhase p z:ℂ)*w.raw ω z) νₑ :=
    weighted (Complex.continuous_ofReal.measurable.comp (phase_continuous p).measurable)
      (H := 1) (fun z => by rw [Complex.norm_real,Real.norm_eq_abs];exact phase_small p z)
      (w.raw_sample ω)
  rw [Complex.ofReal_sub,w.raw_zero hr ω]
  simp_rw [difference,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_pow,sub_mul,one_mul,mul_assoc]
  erw [integral_sub (w.raw_sample ω) (hi.const_mul _),integral_const_mul,w.phase_raw hr p ω,
    ← mul_assoc,← mul_pow,← Complex.ofReal_mul,w.undo_mul,Complex.ofReal_one,one_pow,one_mul]
end Width

end Kernel
end Critical.Waves
end
