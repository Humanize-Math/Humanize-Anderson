import Critical.AlarmMassRare
import Critical.AlarmMassInputs
import FixedMass.QuadraticTightnessCovarianceLocalization

/-! The leading constant projection on the resampled noise and the
cost of its actual initial clamp. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed
open scoped FixedMass InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff) (B : ℝ)

theorem constant_integral (u : C(UnitTorus,ℂ)) :
    (⟪unitVector,torusMultiplication u unitVector⟫_ℂ).re = ∫ y, (u y).re := by
  have he : ⇑unitVector =ᵐ[(volume : Measure UnitTorus)] fun _ => (1 : ℂ) := by
    simpa only [unitVector,inv_one,one_pow,Complex.ofReal_one] using
      torusOperatorMode_zero_coe (L := 1)
  have hh : ⟪unitVector,torusMultiplication u unitVector⟫_ℂ = ∫ y, u y := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,torusMultiplication_coe u unitVector] with y hy h
    rw [RCLike.inner_apply,h,hy,mul_one,map_one,mul_one]
  rw [hh]
  exact (integral_re (𝕜 := ℂ)
    (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

theorem actual_average :
    ∀ᵐ z ∂(normalProduct P : Measure (Ω × ℝ)), (∫ y, (Resampling.field φ W i z y).re) = z.2 := by
  have he := ae_integral_mollified_actual_noise_eq_constant W φ i.positive
  change ∀ᵐ z ∂(P : Measure Ω).prod (gaussianReal 0 1), _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz
  have hi : Integrable (fun y => (φ.sample W i.ε z.1 y).re) :=
    (Complex.continuous_re.comp (φ.sample W i.ε z.1).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun y => (φ.sample W i.ε z.1 y).re - constantMode W z.1) :=
    hi.sub (integrable_const _)
  change (∫ y, (φ.sample W i.ε z.1 y).re) = constantMode W z.1 at hz
  simp only [Resampling.field,residual,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.const_apply,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  rw [integral_add hj (integrable_const _),integral_sub hi (integrable_const _),hz,
    integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul,sub_self,zero_add]

def truncation (z : Space Ω) :=
  (⟪unitVector,initialEffectivePotential B i.strength i.ε 0
    (Resampling.field φ (Seed.copy W 0) i z) unitVector⟫_ℂ).re - linear i z

theorem truncation_eq (z : Space Ω) :
    truncation W φ i B z =
      (∫ y, (clampedPotential B i.strength i.ε
        (Resampling.field φ (Seed.copy W 0) i z) y).re) - linear i z := by
  rw [truncation,initialEffectivePotential,constant_integral]
  simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply,Complex.ofReal_zero,
    sub_zero]

theorem truncation_meas : Measurable (truncation W φ i B) := by
  have hc : Continuous (fun f => (⟪unitVector,
      initialEffectivePotential B i.strength i.ε 0 f unitVector⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner
      ((Seed.continuous_potential B i.strength i.ε 0).clm_apply continuous_const))
  exact (hc.measurable.comp (Resampling.field_measurable φ (Seed.copy W 0) i)).sub
    (measurable_const.mul measurable_snd)

variable {W φ i B} {β L N : ℝ} {s : Setup β}

theorem truncation_square (h : Start φ (Seed.copy W 0) s L B N i) :
    Integrable (fun z => truncation W φ i B z ^ 2) (law P : Measure (Space Ω)) ∧
    (∫ z, truncation W φ i B z ^ 2 ∂(law P : Measure (Space Ω))) ≤
      price (B/i.ε^2) (coupling i.strength i.ε) N := by
  refine exceptional W h.price (truncation_meas W φ i B) ?_ ?_
  · filter_upwards [actual_average (Seed.copy W 0) φ i] with z hz
    intro he
    have hc : clampedPotential B i.strength i.ε (Resampling.field φ (Seed.copy W 0) i z) =
        rawPotential i.strength i.ε (Resampling.field φ (Seed.copy W 0) i z) :=
      not_not.mp he
    rw [truncation_eq,hc]
    simp only [rawPotential,ContinuousMap.coe_mk,Complex.ofReal_re,integral_const_mul,
      hz,linear,sub_self]
  · intro z
    rw [truncation_eq,linear,sub_add_cancel,← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (volume : Measure UnitTorus)) (C := B/i.ε^2)
      (f := fun y => (clampedPotential B i.strength i.ε
        (Resampling.field φ (Seed.copy W 0) i z) y).re) (.of_forall fun y =>
      (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans (clampedPotential_abs_le h.hb.le _ _ y)))

end Critical.Shield.Alarm.Mass
