import Critical.OuterMode
import Critical.StayStationary
import Critical.RecordStationary
import FixedMass.PhysicalInitialLinearNoise

/-! Exact momentum conservation at the original microscopic cutoff.
Translation invariance is invoked on the law of the continuous sample,
so no translation map on the original probability space is required. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)

def amplitude (j : Grid 4) (f : FieldSample) := ⟪torusOperatorMode 1 j,torusMultiplication f oneMode⟫_ℂ

theorem amplitude_continuous (j : Grid 4) : Continuous (amplitude j) := by
  have hc : Continuous (fun f : FieldSample => torusMultiplication f) :=
    torusMultiplicationCLM.continuous
  exact continuous_const.inner (hc.clm_apply continuous_const)

theorem ξ_measurable (j : Grid 4) : Measurable (ξ φ W i j) :=
  (amplitude_continuous j).measurable.comp (φ.measurable_sample W i.ε)

theorem ξ_le (j : Grid 4) (x : Ω) : ‖ξ φ W i j x‖ ≤ ‖φ.sample W i.ε x‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  refine ((torusMultiplication _).le_opNorm _).trans ?_
  rw [oneMode,(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
  exact torusMultiplication_norm_le _

theorem amplitude_shift (z : UnitTorus) (j : Grid 4) (f : FieldSample) :
    amplitude j (Record.Point.translateField z f) =
      amplitude j f * conj (torusOperatorModeFn 1 j z) := by
  have he : torusTranslationIsometry z oneMode = oneMode := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext l
    rw [repr_shift]
    by_cases hl : l = 0
    · simp [hl,torusOperatorModeFn]
    · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,oneMode,
        (torusOperatorMode_orthonormal 1).inner_eq_zero hl,zero_mul]
  have hv : torusMultiplication (Record.Point.translateField z f) =
      torusTranslateOperator z (torusMultiplication f) := by
    rw [torusTranslateOperator_multiplication]
    rfl
  have ht := repr_shift z (torusMultiplication f oneMode) j
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] at ht
  have hu : (torusTranslationIsometry z).symm oneMode = oneMode :=
    (torusTranslationIsometry z).symm_apply_eq.mpr he.symm
  rw [amplitude,hv,torusTranslateOperator_apply,hu]
  exact ht

def rawCov (j k : Grid 4) := ∫ x, ξ φ W i j x * ξ φ W i k x ∂(P : Measure Ω)

theorem raw_zero (j k : Grid 4) (hne : j + k ≠ 0) : rawCov φ W i j k = 0 := by
  have hn : ∃ z : UnitTorus, torusOperatorModeFn 1 (j+k) z ≠ 1 := by
    by_contra! hh
    apply hne
    apply (torusOperatorMode_orthonormal 1).linearIndependent.injective
    apply Lp.ext
    filter_upwards [torusOperatorMode_coe (L := 1) (j+k),torusOperatorMode_coe (L := 1) (0:Grid 4)]
      with z hp hq
    rw [hp,hq,hh]
    simp [torusOperatorModeFn]
  obtain ⟨z,hz⟩ := hn
  let μ := (P : Measure Ω).map (φ.sample W i.ε)
  let F (f : FieldSample) := amplitude j f * amplitude k f
  have hm : Measurable F := ((amplitude_continuous j).mul (amplitude_continuous k)).measurable
  have ht : MeasurePreserving (Record.Point.translateField z) μ μ :=
    φ.measurePreserving_sample_translate W i.positive z
  have hv : rawCov φ W i j k = ∫ f, F f ∂μ :=
    (integral_map (φ.measurable_sample W i.ε).aemeasurable hm.aestronglyMeasurable).symm
  have he : (∫ f, F f ∂μ) = (∫ f, F f ∂μ) * conj (torusOperatorModeFn 1 (j+k) z) := by
    conv_lhs => rw [← ht.map_eq,integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable]
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with f
    have hh : torusOperatorModeFn 1 (j+k) z =
        torusOperatorModeFn 1 j z * torusOperatorModeFn 1 k z := by
      simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.add_apply,
        fourier_add,Finset.prod_mul_distrib]
    simp only [F,amplitude_shift,hh,map_mul]
    ring
  rw [hv]
  by_contra h
  have hm' := mul_left_cancel₀ h ((mul_one _).trans he)
  exact hz (by simpa using congrArg conj hm'.symm)

theorem raw_norm (j : Grid 4) :
    rawCov φ W i (-j) j = ((∫ x, ‖ξ φ W i j x‖^2 ∂(P : Measure Ω)):ℝ) := by
  rw [rawCov,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [← ξ_conj,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Critical.Trajectory.FirstContact.Outer
