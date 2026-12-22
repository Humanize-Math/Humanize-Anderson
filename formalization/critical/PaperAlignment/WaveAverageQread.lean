import PaperAlignment.WaveAverageAdjust

/-! The diagonal change includes a deterministic constant, canceled
exactly by centering. -/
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

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

def diagGap (p : Grid 4) (ω : Space Ω) :=
  v.measureAt 1 0 ω - v.measureAt 1 p ω

theorem measure_integrable (Q : ProbabilityMeasure (Space Ω)) (p : Grid 4) :
    Integrable (v.measureAt 1 p) (Q : Measure (Space Ω)) := by
  have hm := (innerSL ℂ (e₀ p)).measurable.comp (v.measurable.apply_continuousLinearMap (e₀ p))
  have hi : Integrable (fun ω => (⟪e₀ p,v.R ω (e₀ p)⟫_ℂ).re) (Q : Measure (Space Ω)) := by
    refine Integrable.re (.mono' (integrable_const (‖e₀ p‖*(y.S/(β/2)*‖e₀ p‖)))
      hm.aestronglyMeasurable (.of_forall fun ω => ?_))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((v.R ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (v.bound ω) (norm_nonneg _))) (norm_nonneg _))
  exact (hi.const_mul ((coefficient y.S 1 p)^2)).sub' (integrable_const (coefficient y.S 1 p))

include ha hr
theorem adjusted_raw (p : Grid 4) :
    Represents νₑ w.raw (fun ω => v.diagGap p ω + shiftAt y p)
      (Waves.Kernel.difference p (ratioAt y p * w.undo p)) := by
  intro ω
  have hi : Integrable (fun z => (testPhase p z:ℂ)*w.raw ω z) νₑ :=
    Waves.Kernel.weighted (Complex.continuous_ofReal.measurable.comp (phase_continuous p).measurable)
      (H := 1) (fun z => by rw [Complex.norm_real,Real.norm_eq_abs];exact phase_small p z)
      (w.raw_sample ω)
  dsimp only
  rw [show v.diagGap p ω + shiftAt y p =
    Waves.Kernel.U v.changed 0 ω - ratioAt y p ^2 * Waves.Kernel.U v.changed p ω by
      rw [diagGap,v.actual_zero ha,v.actual_diagonal p];ring,Complex.ofReal_sub,w.raw_zero hr ω]
  simp_rw [Waves.Kernel.difference,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_pow,sub_mul,one_mul,mul_assoc]
  erw [integral_sub (w.raw_sample ω) (hi.const_mul _),integral_const_mul,w.phase_raw hr p ω,
    ← mul_assoc,← mul_pow,← Complex.ofReal_mul,mul_assoc (ratioAt y p),w.undo_mul,mul_one]

theorem adjusted_read (Q : ProbabilityMeasure (Space Ω)) (p : Grid 4) :
    Represents νₑ (w.centered Q)
      (fun ω => v.diagGap p ω - ∫ x, v.diagGap p x ∂(Q : Measure (Space Ω)))
      (Waves.Kernel.difference p (ratioAt y p * w.undo p)) := by
  have hi : Integrable (v.diagGap p) (Q : Measure (Space Ω)) :=
    (v.measure_integrable Q 0).sub' (v.measure_integrable Q p)
  have he := w.recenter Q (v.adjusted_raw ha w hr p) (difference_cont _ _).measurable
    (difference_bound _ _)
  have eq : (∫ x, v.diagGap p x + shiftAt y p ∂(Q : Measure (Space Ω))) =
      (∫ x, v.diagGap p x ∂(Q : Measure (Space Ω))) + shiftAt y p := by
    rw [integral_add hi (integrable_const _)]
    simp
  simpa only [eq,add_sub_add_right_eq_sub] using he

end Reference
end Critical.Shield.Reset
end
