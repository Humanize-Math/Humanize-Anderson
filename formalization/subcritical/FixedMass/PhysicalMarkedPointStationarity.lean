import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.PhysicalMarkedPointPathState

/-! Marked pointwise bounds move to arbitrary endpoints under the
actual translation-invariant Gaussian–Poisson law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem law_physicalMarkedHeatKernel_translate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t B ε : ℝ} (ht : 0 < t)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (x y a : UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    let J (p : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked (cutoffGreen m τ hm hτ) (U.operator p)
    μ.map (fun p => physicalHeatSmoothedKernel ht (J p) (a+x,a+y)) =
      μ.map (fun p => physicalHeatSmoothedKernel ht (J p) (x,y)) := by
  intro μ U J
  let T := torusTranslationIsometry a
  let f (_ : Unit) := physicalHeatVector ht (a+y)
  let g := physicalHeatVector ht (a+x)
  let F (p : Ω × (Fin n → UnitTorusCandidate)) (i : Unit) := effectiveAction m τ hm hτ (U.operator p) (f i)
  let G (p : Ω × (Fin n → UnitTorusCandidate)) (i : Unit) :=
    effectiveAction m τ hm hτ (torusTranslateOperator a (U.operator p)) (f i)
  let H (z : Unit → UnitTorusL2 × UnitTorusL2 × UnitTorusL2) := ⟪g,(z ()).2.1⟫_ℂ
  have hK : unitTorusOperatorConjugation T (cutoffGreen m τ hm hτ) = cutoffGreen m τ hm hτ := by
    rw [show T = torusTranslationIsometry a from rfl,unitTorusOperatorConjugation_translate,torusTranslateOperator_cutoffGreen]
  have hF : Measurable F := measurable_pi_lambda _ fun i => U.measurable_effectiveAction m τ hm hτ (f i)
  have hG : Measurable G := measurable_pi_lambda _ fun i => by
    simpa only [T,unitTorusOperatorConjugation_translate] using U.measurable_effectiveAction_conjugation T m τ hm hτ hK (f i)
  have hH : Measurable H := (innerSL ℂ g).measurable.comp
    (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply ())))
  have hEq : μ.map G = μ.map F := law_physicalEffectiveScreening_translate φ W m τ hm hτ hB hε strength C L q a f
  have h := congrArg (Measure.map H) hEq
  rw [Measure.map_map hH hG,Measure.map_map hH hF] at h
  have hRight : H ∘ F = fun p => physicalHeatSmoothedKernel ht (J p) (a+x,a+y) := rfl
  have hLeft : H ∘ G = fun p => physicalHeatSmoothedKernel ht (J p) (x,y) := by
    funext p
    have hf : T.symm (f ()) = physicalHeatVector ht y := by
      change T.symm (physicalHeatVector ht (a+y)) = _
      rw [← physicalHeatVector_translate ht a,T.symm_apply_apply]
    change ⟪g,(effectiveAction m τ hm hτ (torusTranslateOperator a (U.operator p)) (f ())).2.1⟫_ℂ = _
    rw [← unitTorusOperatorConjugation_translate,effectiveAction_conjugation _ m τ hm hτ hK,hf]
    change ⟪physicalHeatVector ht (a+x),T (J p (physicalHeatVector ht y))⟫_ℂ = _
    rw [← physicalHeatVector_translate ht a,T.inner_map_map]
    rfl
  rw [hLeft,hRight] at h
  exact h.symm

theorem eLpNorm_centeredKernelStatistic_eq_of_map {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {f : Ω → ℝ} {g : Ξ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hLaw : μ.map f = ν.map g) (p : ℕ) :
    eLpNorm (centeredKernelStatistic μ f) p μ = eLpNorm (centeredKernelStatistic ν g) p ν := by
  let c := ∫ z : ℝ,z ∂μ.map f
  have hfE : (∫ x,f x ∂μ) = c := (integral_map hf.aemeasurable aestronglyMeasurable_id).symm
  have hgE : (∫ x,g x ∂ν) = c := by
    dsimp only [c]
    rw [hLaw]
    exact (integral_map hg.aemeasurable (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) (ν.map g))).symm
  let H (z : ℝ) := z-c
  have hH : Measurable H := measurable_id.sub_const _
  have hfEq : centeredKernelStatistic μ f = H ∘ f := by funext ω; simp only [centeredKernelStatistic,H,Function.comp_apply,hfE]
  have hgEq : centeredKernelStatistic ν g = H ∘ g := by funext ω; simp only [centeredKernelStatistic,H,Function.comp_apply,hgE]
  rw [hfEq,hgEq,← eLpNorm_map_measure hH.aestronglyMeasurable hf.aemeasurable,hLaw,
    eLpNorm_map_measure hH.aestronglyMeasurable hg.aemeasurable]

set_option maxHeartbeats 1300000 in
theorem eLpNorm_physicalMarkedPoint_centered_translate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t B ε : ℝ} (ht : 0 < t)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (x y a : UnitTorus) (R : ℝ) (p : ℕ) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    let J (p : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked (cutoffGreen m τ hm hτ) (U.operator p)
    let F (x y : UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) := R^4*(physicalHeatSmoothedKernel ht (J p) (x,y)).re
    eLpNorm (centeredKernelStatistic μ (F (a+x) (a+y))) p μ = eLpNorm (centeredKernelStatistic μ (F x y)) p μ := by
  intro μ U J F
  let G (x y : UnitTorus) (ω : Ω × (Fin n → UnitTorusCandidate)) := physicalHeatSmoothedKernel ht (J ω) (x,y)
  let H (z : ℂ) := R^4*z.re
  have hH : Measurable H := Complex.continuous_re.measurable.const_mul _
  have hJ (f : UnitTorusL2) : Measurable (fun ω => J ω f) := (U.measurable_effectiveAction m τ hm hτ f).snd.fst
  have hG (x y : UnitTorus) : Measurable (G x y) := measurable_kernelPair (A := J) hJ (physicalHeatVector ht x) (physicalHeatVector ht y)
  have hF (x y : UnitTorus) : Measurable (F x y) := hH.comp (hG x y)
  have hEq : μ.map (G (a+x) (a+y)) = μ.map (G x y) := law_physicalMarkedHeatKernel_translate ht φ W m τ hm hτ hB hε strength C L q x y a
  have hLaw := congrArg (Measure.map H) hEq
  rw [Measure.map_map hH (hG (a+x) (a+y)),Measure.map_map hH (hG x y)] at hLaw
  exact eLpNorm_centeredKernelStatistic_eq_of_map (hF (a+x) (a+y)) (hF x y) hLaw p

end FixedMass
