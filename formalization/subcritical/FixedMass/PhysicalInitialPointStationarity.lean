import FixedMass.PhysicalInitialComparablePointTailFull
import FixedMass.PhysicalPointPrefixJointLaw

/-! The initial centered point value and its uncut Gaussian pairing
translate together on the original sample. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem measureReal_centered_sub_comp_measurePreserving
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (Y G : Ξ → ℝ)
    (hY : Measurable Y) (hG : Measurable G) (a : ℝ) :
    μ.real {p | a < |centeredKernelStatistic μ (Y ∘ f) p-G (f p)|} =
      ν.real {p | a < |centeredKernelStatistic ν Y p-G p|} := by
  let E := {p | a < |centeredKernelStatistic ν Y p-G p|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const ((hY.sub_const _).sub hG).abs
  have h : {p | a < |centeredKernelStatistic μ (Y ∘ f) p-G (f p)|} = f ⁻¹' E := by
    ext p
    simp only [mem_setOf_eq,mem_preimage,E,centeredKernelStatistic_comp_measurePreserving hf Y hY]
  rw [h,Measure.real_def,hf.measure_preimage hE.nullMeasurableSet]
  rfl

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem measureReal_centered_physicalInitialPoint_sub_gaussian_translate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r t B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (ht : 0 < t)
    (hB : 0 ≤ B) (hε : 0 < ε) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L R : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (x y : UnitTorus) (a : ℝ) :
    let μ := physicalScreeningProductLaw P L q
    let U := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U' := physicalScreeningOnSchedulePrefix m hm U q (Nat.zero_le n)
    let V := ordinaryEffectivePath hm r U'.operator 0
    let Y (u v : UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) :=
      R^6*(physicalHeatSmoothedKernel ht (V p) (u,v)).re
    let ψ (u v : UnitTorus) := diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump ht u) (fun _ ↦ unitTorusRealHeatBump ht v)
    let G (u v : UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) :=
      microscopicGaussianPairing φ W ε (coupling strength ε) (ψ u v) p.1
    μ.real {p | a < |centeredKernelStatistic μ (Y x y) p-G x y p|} =
      μ.real {p | a < |centeredKernelStatistic μ (Y 0 (y-x)) p-G 0 (y-x) p|} := by
  intro μ U U' V Y ψ G
  let Ξ := C(UnitTorus,ℂ)
  let ξ := φ.sample W ε
  let ν := P.map ξ
  let Z := canonicalClampedScreeningInitial hB strength ε C
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let A (p : Ξ) := effectivePotential K (Z.operator p)
  let Y₀ (u v : UnitTorus) (p : Ξ) := R^6*(physicalHeatSmoothedKernel ht (A p) (u,v)).re
  let G₀ (u v : UnitTorus) (p : Ξ) := coupling strength ε*(∫ z, ψ u v z*(p z).re)
  let b (u : Ξ) := u.comp ⟨(·-x),continuous_id.sub continuous_const⟩
  have hb : MeasurePreserving b ν ν := φ.measurePreserving_sample_translate W hε x
  have hξ : Measurable ξ := φ.measurable_sample W ε
  have hF : MeasurePreserving (ξ ∘ Prod.fst) μ ν :=
    (show MeasurePreserving ξ P ν from ⟨hξ,rfl⟩).comp (measurePreserving_physicalScreeningProductLaw_fst P L q)
  have hY₀ (u v : UnitTorus) : Measurable (Y₀ u v) := by
    have hV (f : UnitTorusL2) : Measurable (fun ω ↦ A ω f) :=
      (Z.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst
    exact (Complex.continuous_re.measurable.comp
      ((innerSL ℂ (physicalHeatVector ht u)).measurable.comp (hV (physicalHeatVector ht v)))).const_mul _
  have hG₀ (u v : UnitTorus) : Measurable (G₀ u v) := by
    have hEval : Continuous (fun p : Ξ × UnitTorus ↦ p.1 p.2) := continuous_eval
    let F (p : Ξ × UnitTorus) := ψ u v p.2*(p.1 p.2).re
    have hJ : Measurable F := ((ψ u v).continuous.measurable.comp measurable_snd).mul
      (Complex.continuous_re.measurable.comp hEval.measurable)
    exact hJ.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  have hY (u v : UnitTorus) : Y u v = Y₀ u v ∘ (ξ ∘ Prod.fst) := by
    funext p
    have hU : U'.operator p = Z.operator (ξ p.1) := by
      rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningPrefixOperator_zero]
      have hBase : Z.reindex ξ hξ = U := ScreeningPotentialSection.ext_value_bound rfl rfl
      rw [← hBase,ScreeningPotentialSection.operator_reindex]
    change R^6*(physicalHeatSmoothedKernel ht (ordinaryEffectivePath hm r U'.operator 0 p) (u,v)).re = _
    rw [ordinaryEffectivePath_eq_at_logRadius hm hr]
    have hK : cutoffGreen m ((r*Real.exp 0)^2) hm (pow_pos (mul_pos hr (Real.exp_pos 0)) 2) = K := by
      dsimp only [K]
      congr 1
      simp
    change R^6*(physicalHeatSmoothedKernel ht (effectivePotential
      (cutoffGreen m ((r*Real.exp 0)^2) hm (pow_pos (mul_pos hr (Real.exp_pos 0)) 2))
      (U'.operator p)) (u,v)).re = _
    rw [hU,hK]
    rfl
  have hG (u v : UnitTorus) : G u v = G₀ u v ∘ (ξ ∘ Prod.fst) := rfl
  have hYshift (u v : UnitTorus) : Y₀ (x+u) (x+v) ∘ b = Y₀ u v := by
    funext p
    have hBase : Z.reindex b hb.measurable = Z.translate x := ScreeningPotentialSection.ext_value_bound rfl rfl
    have hZ : Z.operator (b p) = torusTranslateOperator x (Z.operator p) := by
      rw [← Z.operator_reindex b hb.measurable,hBase,Z.operator_translate]
    have hK : unitTorusOperatorConjugation (torusTranslationIsometry x) K = K := by
      rw [unitTorusOperatorConjugation_translate,torusTranslateOperator_cutoffGreen]
    have hA : A (b p) = unitTorusOperatorConjugation (torusTranslationIsometry x) (A p) := by
      change effectivePotential K (Z.operator (b p)) = _
      rw [hZ,← unitTorusOperatorConjugation_translate,effectivePotential_conjugation (torusTranslationIsometry x) hK]
    change R^6*(⟪physicalHeatVector ht (x+u),A (b p) (physicalHeatVector ht (x+v))⟫_ℂ).re = _
    rw [hA,← physicalHeatVector_translate ht x,← physicalHeatVector_translate ht x,
      unitTorusOperatorConjugation_apply,(torusTranslationIsometry x).symm_apply_apply,
      (torusTranslationIsometry x).inner_map_map]
    rfl
  have hGshift (u v : UnitTorus) : G₀ (x+u) (x+v) ∘ b = G₀ u v := by
    funext p
    let F (z : UnitTorus) := ψ (x+u) (x+v) z*((b p) z).re
    change coupling strength ε*(∫ z, F z) = coupling strength ε*(∫ z, ψ u v z*(p z).re)
    congr 1
    rw [← integral_add_left_eq_self (μ := (volume : Measure UnitTorus)) F x]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by
      have hu : x+u-(x+z) = u-z := by abel
      have hv : x+v-(x+z) = v-z := by abel
      have h : (b p) (x+z) = p z := by
        change p (x+z-x) = p z
        rw [add_sub_cancel_left]
      simp only [F,h,ψ,diagonalTensorTest_apply,physicalCoarseTensorTest,Fintype.sum_unique,
        unitTorusRealHeatBump,ContinuousMap.coe_mk,hu,hv]
  rw [hY,hY,hG,hG]
  refine (measureReal_centered_sub_comp_measurePreserving hF (Y₀ x y) (G₀ x y) (hY₀ x y) (hG₀ x y) a).trans ?_
  refine Eq.trans ?_ (measureReal_centered_sub_comp_measurePreserving hF (Y₀ 0 (y-x)) (G₀ 0 (y-x))
    (hY₀ 0 (y-x)) (hG₀ 0 (y-x)) a).symm
  have h := measureReal_centered_sub_comp_measurePreserving hb (Y₀ (x+0) (x+(y-x))) (G₀ (x+0) (x+(y-x)))
    (hY₀ _ _) (hG₀ _ _) a
  have hG' (u v : UnitTorus) (p : Ξ) : G₀ (x+u) (x+v) (b p) = G₀ u v p := congrFun (hGshift u v) p
  rw [hYshift 0 (y-x)] at h
  simp only [hG' 0 (y-x)] at h
  simpa only [add_zero,add_sub_cancel] using h.symm

end FixedMass
