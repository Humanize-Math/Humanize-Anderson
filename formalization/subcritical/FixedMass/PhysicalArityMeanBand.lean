import FixedMass.PhysicalMeanPath
import FixedMass.PhysicalArityMassModels
import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.MarkedKernelForm
import FixedMass.PhysicalNonlinearIntervalIdentity
import FixedMass.ScreeningConstantSource

/-! The diagonal arity-one norm in the clock estimates is the absolute
value of the actual real mean used by shooting. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalArityMeanBandUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem unitTorusConstantDomain_coe_eq_fourierBasis :
    (unitTorusConstantDomain : UnitTorusL2) = torusOperatorFourierBasis 1 0 :=
  (torusOperatorFourierBasis_apply (L := 1) 0).symm

set_option maxHeartbeats 2300000 in
theorem physicalArityFullMass_one_scaled_eq_physicalNormalizedMean
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ θ δ ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (strength C L s : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L Q
    let init := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm init Q
    let r := Real.exp s*r₀
    let hr := mul_pos (Real.exp_pos s) hr₀
    let V := ordinaryEffectivePath hm r₀ U.operator s
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    (r^2 : ℝ)*physicalArityFullMass μ hθ V 1 =
      Complex.ofReal (physicalNormalizedMean P L m hm r₀ hB strength ε (φ.sample W ε)
        (φ.measurable_sample W ε) Q (torusOperatorFourierBasis 1 0) (C,s)) := by
  intro μ init U r hr V hGap
  let raw := physicalScreeningOnProduct m hm init Q
  let Vraw := ordinaryEffectivePath hm r₀ raw.operator s
  let τ := r^2
  let hτ := sq_pos_of_pos hr
  let f : UnitTorusL2 := torusOperatorFourierBasis 1 0
  have hτ' : cutoffTime r₀ s = τ := cutoffTime_eq_clockRadius_sq r₀ s
  have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m τ hm hτ := by
    change cutoffGreenPath m hm (cutoffTime r₀ s) = _
    rw [hτ']
    exact cutoffGreenPath_of_pos hm hτ
  have hV : V = effectivePotential (cutoffGreen m τ hm hτ) ∘ U.operator := by
    unfold V ordinaryEffectivePath
    rw [hK]
    rfl
  let c := δ/τ
  have hc : 0 < c := div_pos hδ hτ
  let D := U.bound+U.bound^2*c⁻¹
  have hD : 0 ≤ D := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc.le))
  have hApply (w : UnitTorusL2) : Measurable (fun p ↦ V p w) := by
    rw [hV]
    exact measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m τ hm hτ w
  have hVb (p : Ω × (Fin n → UnitTorusCandidate)) : ‖V p‖ ≤ D := by
    have hh := (effective_fields_norm_le hm hτ hc (U.operator p) (U.operator_inner_symmetric p) (hGap p)).1
    rw [hV]
    exact hh.trans (add_le_add (U.operator_norm_le p) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le p) _) (inv_nonneg.mpr hc.le)))
  have hReal (p : Ω × (Fin n → UnitTorusCandidate)) :
      kernelPair (V p) f f = (kernelPair (V p) f f).re := by
    have hI : IsUnit (1-U.operator p*cutoffGreen m τ hm hτ) := by
      rw [← hK]
      apply physicalScreeningGapAt_isUnit_cutoffGreenLog hm hδ hr₀ U p s
      simpa only [r,mul_comm r₀ (Real.exp s)] using hGap p
    have hh : ⟪V p f,f⟫_ℂ = ⟪f,V p f⟫_ℂ := by
      rw [hV]
      exact effectivePotential_inner_symmetric hm hτ hI (U.operator_inner_symmetric p) f f
    have hConj : star (kernelPair (V p) f f) = kernelPair (V p) f f :=
      (inner_conj_symm (V p f) f).trans hh
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · have hIm := congrArg Complex.im hConj
      simp only [Complex.star_def,Complex.conj_im] at hIm
      simp only [Complex.ofReal_im]
      linarith
  have ha : physicalArityFullMass μ hθ V 1 = ∫ p,kernelPair (V p) f f ∂μ :=
    physicalArityFullMass_one_eq_testedMean μ hθ hD V hApply hVb
  have hAlias : V = Vraw ∘ validScreeningSample := by
    funext p
    change effectivePotential (cutoffGreenLog m hm r₀ s) (U.operator p) =
      effectivePotential (cutoffGreenLog m hm r₀ s) (raw.operator (validScreeningSample p))
    exact congrArg (effectivePotential (cutoffGreenLog m hm r₀ s))
      (physicalScreeningValidOnProduct_operator hm init Q p)
  have hAE : (fun p ↦ (kernelPair (V p) f f).re) =ᵐ[μ]
      fun p ↦ (kernelPair (Vraw p) f f).re := by
    filter_upwards [ae_validScreeningSample_eq P L Q] with p hp
    rw [hAlias]
    simp only [Function.comp_apply,hp,id_eq]
  rw [ha]
  have he : (∫ p,kernelPair (V p) f f ∂μ) = Complex.ofReal (∫ p,(kernelPair (Vraw p) f f).re ∂μ) := by
    calc
      _ = ∫ p,((kernelPair (V p) f f).re : ℂ) ∂μ := integral_congr_ae (.of_forall hReal)
      _ = Complex.ofReal (∫ p,(kernelPair (V p) f f).re ∂μ) := integral_ofReal
      _ = _ := congrArg Complex.ofReal (integral_congr_ae hAE)
  rw [he,← Complex.ofReal_mul]
  unfold physicalNormalizedMean
  congr 1
  change r^2 * (∫ p,(kernelPair (Vraw p) f f).re ∂μ) =
    ∫ p,cutoffTime r₀ s*(kernelPair (Vraw p) f f).re ∂μ
  rw [integral_const_mul,hτ']

theorem physicalArityFullMass_one_scaled_norm_eq_physicalNormalizedMean
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ θ δ ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (strength C L s : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L Q
    let init := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm init Q
    let r := Real.exp s*r₀
    let hr := mul_pos (Real.exp_pos s) hr₀
    let V := ordinaryEffectivePath hm r₀ U.operator s
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    r^2*‖physicalArityFullMass μ hθ V 1‖ =
      |physicalNormalizedMean P L m hm r₀ hB strength ε (φ.sample W ε) (φ.measurable_sample W ε)
        Q (torusOperatorFourierBasis 1 0) (C,s)| := by
  intro μ init U r hr V hGap
  have h := congrArg norm (physicalArityFullMass_one_scaled_eq_physicalNormalizedMean
    φ W hm hr₀ hθ hδ hB strength C L s Q hGap)
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs (physicalNormalizedMean P L m hm r₀ hB strength ε
    (φ.sample W ε) (φ.measurable_sample W ε) Q (torusOperatorFourierBasis 1 0) (C,s)),
    Real.norm_of_nonneg (sq_nonneg (Real.exp s*r₀))] using h

end FixedMass
