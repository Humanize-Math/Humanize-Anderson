import FixedMass.RareCenteredPhysicalHeatVector
import FixedMass.RareRayleighPhysicalNorm
import FixedMass.PhysicalEffectiveKernelReal

/-! Real centered transport preserves all matrix elements of the actual
physical heat probes, including those of the scaled resolvent. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalHeatVector_conjugation_eq {t : ℝ} (ht : 0 < t) (x : UnitTorus) :
    unitTorusL2Conjugation (physicalHeatVector ht x) = physicalHeatVector ht x := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (physicalHeatVector ht x),
    eventuallyEq_physicalHeatVector ht x] with y hy hhy
  rw [hy,hhy,torusHeatKernel,Complex.conj_ofReal]

theorem rarePhysicalCutoffHeatProbe_conjugation_eq {m τ t : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (ht : 0 < t) (x : UnitTorus) :
    unitTorusL2Conjugation (rarePhysicalCutoffHeatProbe hm hτ ht x) = rarePhysicalCutoffHeatProbe hm hτ ht x := by
  let K := cutoffGreen m τ hm hτ
  have hK := cutoffGreen_isDomainInverse hm hτ
  have hInj : Injective K := by
    intro f g h
    have hg : (⟨K f,hK.inDomain f⟩ : UnitTorusDomain) = ⟨K g,hK.inDomain g⟩ := Subtype.ext h
    have he := congrArg (regularizedFree m τ hm hτ) hg
    rw [hK.apply_inverse f,hK.apply_inverse g] at he
    exact he
  apply hInj
  rw [show K (unitTorusL2Conjugation (rarePhysicalCutoffHeatProbe hm hτ ht x)) =
      unitTorusL2Conjugation (K (rarePhysicalCutoffHeatProbe hm hτ ht x)) from
    (cutoffGreen_conjugation_commutes hm hτ _).symm]
  rw [cutoffGreen_rarePhysicalCutoffHeatProbe,physicalHeatVector_conjugation_eq]

theorem rareCenteredUnitRealification_norm_le (L : ℝ) [Fact (0 < L)] (f : UnitTorusL2) :
    ‖rareCenteredUnitRealification L f‖ ≤ ‖f‖ := by
  let R := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
  have hr : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z => by
      simpa only [one_mul,Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have hR : ‖R‖ ≤ 1 := (Complex.reCLM.norm_compLpL_le (p := 2) (μ := volume)).trans hr
  change ‖centeredTorusL2Embedding L (R (rareTorusRescaling L f))‖ ≤ ‖f‖
  rw [(centeredTorusL2Embedding L).norm_map]
  exact ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))).trans_eq
    (by rw [one_mul,(rareTorusRescaling L).norm_map])

theorem rareRescaledRealPart_complexify (L : ℝ) [Fact (0 < L)] (f : UnitTorusL2)
    (hf : unitTorusL2Conjugation f = f) :
    rareTorusComplexify L (Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L)) (rareTorusRescaling L f)) =
      rareTorusRescaling L f := by
  let T := rareTorusRescaling L
  let R := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
  have hReal : ∀ᵐ y ∂(volume : Measure UnitTorus), (f y).im = 0 := by
    filter_upwards [unitTorusL2Conjugation_coe f] with y hy
    rw [hf] at hy
    have h := congrArg Complex.im hy
    rw [Complex.conj_im] at h
    linarith only [h]
  have hReal' : ∀ᵐ y ∂(ENNReal.ofReal (L^4) • (volume : Measure UnitTorus)), (f y).im = 0 :=
    (Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr (pow_pos (Fact.out : 0 < L) 4)).ne').2 hReal
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (R (T f)),Complex.reCLM.coeFn_compLpL (T f),
    rareTorusRescaling_coe L f,(rareTorusDilation_measurePreserving L).quasiMeasurePreserving.ae hReal'] with y hy hz hT hfy
  change ((Complex.ofRealCLM.compLpL 2 (volume : Measure (PAMTorus L))) (R (T f))) y = (T f) y
  change (R (T f)) y = ((T f) y).re at hz
  change (T f) y = _ at hT
  rw [hy,hz,hT,Complex.ofRealCLM_apply]
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im,Complex.mul_im,Complex.ofReal_im,hfy,mul_zero,zero_mul,add_zero]

theorem rareCenteredUnitRealification_apply_realize (L : ℝ) [Fact (0 < L)]
    (A : PhysicalTorusOperator L) (f : UnitTorusL2) (hf : unitTorusL2Conjugation f = f) :
    rareCenteredRealize A (rareCenteredUnitRealification L f) =
      centeredTorusL2Embedding L (Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L)) (A (rareTorusRescaling L f))) := by
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  let J := rareTorusComplexify L
  let R := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
  let T := rareTorusRescaling L
  have hE : E.adjoint ∘L E = 1 := E.norm_map_iff_adjoint_comp_self.mp
    (centeredTorusL2Embedding L).norm_map
  change E (R (A (J (E.adjoint (E (R (T f))))))) = E (R (A (T f)))
  rw [← ContinuousLinearMap.comp_apply E.adjoint E,hE,ContinuousLinearMap.one_apply,
    rareRescaledRealPart_complexify L f hf]

theorem rareCenteredUnitRealification_pairing (L : ℝ) [Fact (0 < L)]
    (A : PhysicalTorusOperator L) (f g : UnitTorusL2)
    (hf : unitTorusL2Conjugation f = f) (hg : unitTorusL2Conjugation g = g) :
    ⟪rareCenteredUnitRealification L f,rareCenteredRealize A (rareCenteredUnitRealification L g)⟫_ℝ =
      (⟪rareTorusRescaling L f,A (rareTorusRescaling L g)⟫_ℂ).re := by
  let E := centeredTorusL2Embedding L
  let R := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
  let T := rareTorusRescaling L
  rw [rareCenteredUnitRealification_apply_realize L A g hg]
  change ⟪E (R (T f)),E (R (A (T g)))⟫_ℝ = _
  rw [E.inner_map_map]
  have h := rareRealOperator_inner_eq_re A (R (T f)) (R (T g))
  change ⟪R (T f),R (A (rareTorusComplexify L (R (T g))))⟫_ℝ = _ at h
  rw [rareRescaledRealPart_complexify L f hf,rareRescaledRealPart_complexify L g hg] at h
  exact h

end FixedMass
