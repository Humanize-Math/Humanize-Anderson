import Critical.ShortFeatureSplit

/-! Endpoint probabilities for the six cubic contractions. Convolution
of the stripped scalar feature against one endpoint gives the prescribed
heat profile everywhere, including the diagonal. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)


def heatPair {w : ℝ} (hw : 0 < w) : Legs Ends where
  atPair p := (physicalHeatProbeMeasure (smoothingTime w) p.1).prod
    (physicalHeatProbeMeasure (smoothingTime w) p.2)
  finite p := by
    letI := physicalHeatProbeMeasure_isProbability (smoothing_pos hw) p.1
    letI := physicalHeatProbeMeasure_isProbability (smoothing_pos hw) p.2
    infer_instance

private theorem asProfile : ∀ᵐ x ∂(volume : Measure UnitTorus),
    ψ hw h₁ z x = (profile w z x:ℂ) := by
  let f := ψ hw h₁ z
  have he (k : Grid 4) : ⟪torusOperatorMode 1 k,f⟫_ℂ = (ψCoeff w z k : ℂ) := by
    simpa only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
      using ψ_coeff hw h₁ z k
  have hj : unitTorusL2Conjugation f = f := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hc := unitTorusL2Conjugation_inner (torusOperatorMode 1 (-k)) f
    rw [unitTorusL2Conjugation_mode,neg_neg] at hc
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      hc,he,he,Complex.conj_ofReal]
    simp [ψCoeff,matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  filter_upwards [unitTorusL2Conjugation_coe f,ψ_ae hw h₁ z] with x hx hy
  rw [hj] at hx
  have hi := congrArg Complex.im hx
  rw [Complex.conj_im] at hi
  rw [profile,← hy]
  exact Complex.ext rfl (show (f x).im = 0 by linarith only [hi])

private theorem everywhere (x : UnitTorus) :
    ⟪physicalHeatVector (smoothing_pos hw) x,
      heatStep hw (tailHeat w z (preProfile hw h₁ z))⟫_ℂ = (profile w z x : ℂ) := by
  let f := preProfile hw h₁ z
  let g := heatStep hw (tailHeat w z f)
  have he : heatStep hw g = ψ hw h₁ z :=
    (heatStep_twice hw z f).trans (restore_profile hw z h₁)
  have ha := (physicalHeat_apply_eventuallyEq_inner (smoothing_pos hw) g).symm
  change _ =ᵐ[(volume : Measure UnitTorus)] ⇑(heatStep hw g) at ha
  rw [he] at ha
  have hh : Continuous (fun x => (profile w z x:ℂ)) := by unfold profile; fun_prop
  exact congrFun (Measure.eq_of_ae_eq (ha.trans (asProfile hw h₁ z))
    ((continuous_physicalHeatVector _).inner continuous_const) hh) x

theorem leg_profile (x : UnitTorus) :
    (∫ y, ⟪probe hw z y,preProfile hw h₁ z⟫_ℂ
      ∂physicalHeatProbeMeasure (smoothingTime w) x) = (profile w z x:ℂ) := by
  let t := smoothingTime w
  let g := heatStep hw (tailHeat w z (preProfile hw h₁ z))
  have hm : Measurable (fun y => ENNReal.ofReal (compactTorusHeat4 1 t (x-y))) :=
    ((compactTorusHeat4_measurable 1 t).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hn (y : UnitTorus) : 0 ≤ compactTorusHeat4 1 t (x-y) := periodHeat4Real_nonneg _ _ _
  rw [← everywhere hw h₁ z,physicalHeatProbeMeasure,
    integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_inner hw z (preProfile hw h₁ z),eventuallyEq_physicalHeatVector
    (smoothing_pos hw) x] with y hy hx
  rw [ENNReal.toReal_ofReal (hn y),Complex.real_smul,hy,hx,RCLike.inner_apply]
  change ((compactTorusHeat4 1 t (x-y):ℂ) * g y) = g y * conj ((compactTorusHeat4 1 t (x-y):ℝ):ℂ)
  rw [Complex.conj_ofReal,mul_comm]

end Critical.ShortTest.HeatVectors
