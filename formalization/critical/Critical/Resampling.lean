import Critical.Condition
import Critical.Interpolated

/-!
# Terminal field with an independent Gaussian constant mode

Only the constant coefficient is resampled. The residual field retains
its original sample space, so its spectral data can depend on the first
coordinate alone. The field law, the physical inverse law and the noise
operator tail are unchanged.
-/
noncomputable section
namespace Critical.Resampling
open PAM4D FixedMass MeasureTheory ProbabilityTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def field (i : Cutoff) (x : Ω × ℝ) : FieldSample :=
  residual φ W i x.1 + ContinuousMap.const UnitTorus (x.2 : ℂ)

private def combine (x : FieldSample × ℝ) : FieldSample :=
  x.1 + ContinuousMap.const UnitTorus (x.2 : ℂ)

private theorem combine_measurable : Measurable combine :=
  (show Continuous combine from
    continuous_fst.add (continuous_unitTorusConstantNoise.comp continuous_snd)).measurable

theorem field_measurable (i : Cutoff) : Measurable (field φ W i) :=
  combine_measurable.comp ((residual_measurable φ W i).prodMap measurable_id)

theorem field_law (i : Cutoff) :
    (normalProduct P : Measure (Ω × ℝ)).map (field φ W i) =
      (P : Measure Ω).map (φ.sample W i.ε) := by
  have hr := residual_measurable φ W i
  have hm := hr.prodMk (show Measurable (constantMode W) from W.measurable_evaluate _)
  have hp : (normalProduct P : Measure (Ω × ℝ)).map (Prod.map (residual φ W i) id) =
      (restLaw φ W i : Measure FieldSample).prod (gaussianReal 0 1) := by
    change ((P : Measure Ω).prod (gaussianReal 0 1)).map _ = _
    rw [← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id]
    rfl
  change (normalProduct P : Measure (Ω × ℝ)).map
    (combine ∘ Prod.map (residual φ W i) id) = _
  rw [← Measure.map_map combine_measurable (hr.prodMap measurable_id), hp,
    ← constant_independent, Measure.map_map combine_measurable hm]
  simp only [Function.comp_def,combine,residual,sub_add_cancel]

theorem event (i : Cutoff) {S : Set FieldSample} (hS : MeasurableSet S) :
    (normalProduct P : Measure (Ω × ℝ)) (field φ W i ⁻¹' S) =
      (P : Measure Ω) (φ.sample W i.ε ⁻¹' S) := by
  rw [← Measure.map_apply (field_measurable φ W i) hS, field_law,
    Measure.map_apply (φ.measurable_sample W i.ε) hS]

theorem nonunit_null (i : Cutoff) (c : ℝ) :
    (normalProduct P : Measure (Ω × ℝ))
      {x | ¬ IsUnit (fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1) (field φ W i x))} = 0 := by
  have hm : IsOpen {f : FieldSample |
      IsUnit (fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1) f)} :=
    (Units.isOpen (R := UnitTorusOperator)).preimage
      (continuous_fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1))
  refine (event φ W i hm.measurableSet.compl).trans ?_
  have h : ∀ᵐ ω ∂(P : Measure Ω),
      IsUnit (fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1) (φ.sample W i.ε ω)) :=
    (inverse_valid φ W i c).mono fun _ hω =>
      fixedMassFactor_isUnit_of_domainInverse 1 zero_lt_one i.strength i.ε (c-1) _ hω
  exact ae_iff.mp h

theorem ae_unit (i : Cutoff) (c : ℝ) :
    ∀ᵐ x ∂(normalProduct P : Measure (Ω × ℝ)),
      IsUnit (fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1) (field φ W i x)) :=
  ae_iff.mpr (nonunit_null φ W i c)

theorem ae_inverse (i : Cutoff) (c : ℝ) :
    ∀ᵐ x ∂(normalProduct P : Measure (Ω × ℝ)), IsDomainInverse
      (fixedMassOperator 1 i.strength i.ε (c-1) (field φ W i x))
      (fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1) (field φ W i x)) :=
  (ae_unit φ W i c).mono fun _ hx =>
    fixedMassInverseVersion_isDomainInverse 1 zero_lt_one i.strength i.ε (c-1) _ hx

def X (i : Cutoff) (c : ℝ) (x : Ω × ℝ) : Fourier :=
  kernel16 (fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1) (field φ W i x))

theorem X_measurable (i : Cutoff) (c : ℝ) : Measurable (X φ W i c) :=
  kernel16_continuous.measurable.comp <|
    (measurable_fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1)).comp
      (field_measurable φ W i)

theorem X_law (i : Cutoff) (c : ℝ) :
    (normalProduct P : Measure (Ω × ℝ)).map (X φ W i c) =
      (physicalLaw φ W i c : Measure Fourier) := by
  let F := kernel16 ∘ fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1)
  have hm : Measurable F := kernel16_continuous.measurable.comp
    (measurable_fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1))
  change (normalProduct P : Measure (Ω × ℝ)).map (F ∘ field φ W i) = _
  rw [← Measure.map_map hm (field_measurable φ W i), field_law,
    Measure.map_map hm (φ.measurable_sample W i.ε)]
  rfl

theorem tail (i : Cutoff) (a : ℝ) :
    (normalProduct P : Measure (Ω × ℝ)).real
      {x | a < ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (field φ W i x)‖} =
      (P : Measure Ω).real
        {ω | a < ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (φ.sample W i.ε ω)‖} := by
  have hm : MeasurableSet {f : FieldSample |
      a < ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) f‖} :=
    measurableSet_lt measurable_const (continuous_torusScaledNoiseOperator _).norm.measurable
  exact congrArg ENNReal.toReal (event φ W i hm)

end Critical.Resampling
