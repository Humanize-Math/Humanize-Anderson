import FixedMass.PhysicalTerminalConstantCovariance
import FixedMass.PoissonScheduleConditioning
import FixedMass.ScreeningGapMeasurability

/-! Average the conditional Gaussian mixed response on the original physical product. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalTerminalGaussianRate_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalGaussianScreeningInitial {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ) :
    ScreeningPotentialSection (C(UnitTorus, ℂ) × ℝ) :=
  clampedScreeningInitial hB strength ε counterterm reconstructedGaussianNoise continuous_reconstructedGaussianNoise.measurable

def physicalGaussianTerminalClip (B strength ε : ℝ) {n : ℕ} :
    Set ((C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate)) :=
  {p | clampedPotential B strength ε (reconstructedGaussianNoise p.1) ≠
    rawPotential strength ε (reconstructedGaussianNoise p.1)}

theorem measurableSet_physicalGaussianTerminalClip {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (n : ℕ) :
    MeasurableSet (physicalGaussianTerminalClip B strength ε (n := n)) :=
  (continuous_reconstructedGaussianNoise.measurable.comp measurable_fst)
    (measurableSet_physicalPotentialClipped hB strength ε)

theorem integrable_physicalScreeningRareCountOnProduct_toReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L : ℝ) :
    Integrable (fun p ↦ (physicalScreeningRareCountOnProduct m hm K U q p).toReal) (physicalScreeningProductLaw P L q) := by
  have h := lintegral_physicalScreeningRareCountOnProduct_le_sum P m hm K U q L (fun _ ↦ 1)
    (fun i x ↦ prob_le_one)
  have hFin : (∑ i : Fin n, ENNReal.ofReal (actualActivationDerivConstant (q i).delta * (K : ℝ) * L ^ 2 /
      (q i).radius ^ 2) * 1) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ by simp
  exact integrable_toReal_of_lintegral_ne_top (measurable_physicalScreeningRareCountOnProduct m hm K U q).aemeasurable
    (ne_top_of_le_ne_top hFin h)

set_option maxHeartbeats 2050000 in
/-- Average the actual conditional constant-mode response over the Gaussian
orthogonal remainder and the complete marked Poisson schedule. -/
theorem abs_integral_physicalGaussianTerminalConstant_sub_marked_le
    {n : ℕ} {m τ B strength ε D : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hτm : τ * m ≤ 1) (hB : 0 ≤ B)
    (hg : coupling strength ε ≠ 0) (hD : 0 < D) (counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (P : Measure C(UnitTorus, ℂ)) [IsProbabilityMeasure P] (hδ : ∀ i, 0 < (q i).delta)
    (hGap : ∀ (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts q k c
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        ∀ v : UnitTorusDomain, (D * τ)⁻¹ * ‖(v : UnitTorusL2)‖ ^ 2 ≤
          (⟪(v : UnitTorusL2), screenedOperator m τ hm hτ ((A b).operator t) v⟫_ℂ).re)
    (hI : let U := physicalGaussianScreeningInitial hB strength ε counterterm
      let A := physicalScreeningOnProduct m hm U q
      let ν := physicalScreeningProductLaw (P.prod (gaussianReal 0 1)) L q
      Integrable (fun p ↦ p.1.2 * physicalTerminalConstantObservation m τ hm hτ A p) ν ∧
        Integrable (physicalTerminalConstantMarked m τ hm hτ A) ν) :
    let U := physicalGaussianScreeningInitial hB strength ε counterterm
    let A := physicalScreeningOnProduct m hm U q
    let ν := physicalScreeningProductLaw (P.prod (gaussianReal 0 1)) L q
    let g := coupling strength ε
    let K : ℝ≥0 := ⟨|g|, abs_nonneg _⟩
    |(∫ p, p.1.2 * physicalTerminalConstantObservation m τ hm hτ A p ∂ν) -
      g * (∫ p, physicalTerminalConstantMarked m τ hm hτ A p ∂ν)| ≤
      (8 * D ^ 2 * |g|) * ν.real (physicalGaussianTerminalClip B strength ε) + (2 * (2 * (2 * D + 1) / τ)) *
        (∫⁻ p, physicalScreeningRareCountOnProduct m hm K U q p ∂ν).toReal := by
  intro U A ν g K
  let Q := gaussianReal 0 1
  let C₁ := 8 * D ^ 2 * |g|
  let C₂ := 2 * (2 * (2 * D + 1) / τ)
  let F (p : (C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate)) :=
    p.1.2 * physicalTerminalConstantObservation m τ hm hτ A p
  let J := physicalTerminalConstantMarked m τ hm hτ A
  let T := physicalGaussianTerminalClip B strength ε (n := n)
  let H₁ := T.indicator (1 : (C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate) → ℝ)
  let R := physicalScreeningRareCountOnProduct m hm K U q
  let H₂ (p : (C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate)) := (R p).toReal
  let H (p : (C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate)) := C₁ * H₁ p + C₂ * H₂ p
  have hFM : Measurable F := (measurable_snd.comp measurable_fst).mul (measurable_physicalTerminalConstantObservation m τ hm hτ A)
  have hJM : Measurable J := measurable_physicalTerminalConstantMarked m τ hm hτ A
  have hT : MeasurableSet T := measurableSet_physicalGaussianTerminalClip hB strength ε n
  have hH₁M : Measurable H₁ := measurable_const.indicator hT
  have hRM : Measurable R := measurable_physicalScreeningRareCountOnProduct m hm K U q
  have hH₂M : Measurable H₂ := hRM.ennreal_toReal
  have hHM : Measurable H := (measurable_const.mul hH₁M).add (measurable_const.mul hH₂M)
  letI : IsProbabilityMeasure ν := physicalScreeningProductLaw_isProbabilityMeasure (P.prod Q) L q
  have hH₁I : Integrable H₁ ν := (integrable_const 1).indicator hT
  have hH₂I : Integrable H₂ ν := integrable_physicalScreeningRareCountOnProduct_toReal (P.prod Q) m hm K U q L
  have hHI : Integrable H ν := (hH₁I.const_mul C₁).add (hH₂I.const_mul C₂)
  have hSign (a : ℝ) (ha : a = 1 ∨ a = -1) : 0 ≤ ∫ p, H p - a * (F p - g * J p) ∂ν := by
    let S (p : (C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate)) := H p - a * (F p - g * J p)
    have hSM : Measurable S := hHM.sub (measurable_const.mul (hFM.sub (measurable_const.mul hJM)))
    have hSI : Integrable S ν := hHI.sub (((hI.1).sub (hI.2.const_mul g)).const_mul a)
    apply integral_nonneg_of_poissonSchedule_fixed_centres P Q L q S hSM hSI
    intro k hk
    let Mc := Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ (volume : Measure UnitTorus)
    let Mm := Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark
    letI : ∀ i : Fin n, IsProbabilityMeasure (Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark) :=
      fun _ ↦ Measure.pi.instIsProbabilityMeasure _
    letI : IsProbabilityMeasure Mm := Measure.pi.instIsProbabilityMeasure _
    filter_upwards [ae_integrable_physicalScreeningProductLaw_fixed_centres P Q L q F hFM hI.1 k hk,
      ae_integrable_physicalScreeningProductLaw_fixed_centres P Q L q J hJM hI.2 k hk,
      ae_integrable_physicalScreeningProductLaw_fixed_centres P Q L q H₁ hH₁M hH₁I k hk,
      ae_integrable_physicalScreeningProductLaw_fixed_centres P Q L q H₂ hH₂M hH₂I k hk] with noise hF hJ h₁ h₂
    filter_upwards [hF, hJ, h₁, h₂] with centers hF' hJ' h₁' h₂'
    let p (x : ℝ × (∀ i, Fin (k i) → ℝ)) := ((noise,x.1),unitTorusPoissonScheduleAtCounts k centers x.2)
    have hF'' : Integrable (F ∘ p) (Q.prod Mm) := hF'
    have hJ'' : Integrable (J ∘ p) (Q.prod Mm) := hJ'
    have h₁'' : Integrable (H₁ ∘ p) (Q.prod Mm) := h₁'
    have h₂'' : Integrable (H₂ ∘ p) (Q.prod Mm) := h₂'
    have hSS : Integrable (S ∘ p) (Q.prod Mm) :=
      ((h₁''.const_mul C₁).add (h₂''.const_mul C₂)).sub ((hF''.sub (hJ''.const_mul g)).const_mul a)
    change 0 ≤ ∫ t, ∫ u, (S ∘ p) (t,u) ∂Mm ∂Q
    rw [← integral_prod _ hSS]
    change 0 ≤ ∫ x, (C₁ * (H₁ ∘ p) x + C₂ * (H₂ ∘ p) x) - a * ((F ∘ p) x - g * (J ∘ p) x) ∂Q.prod Mm
    have hAdd : (∫ x, C₁ * (H₁ ∘ p) x + C₂ * (H₂ ∘ p) x ∂Q.prod Mm) =
        (∫ x, C₁ * (H₁ ∘ p) x ∂Q.prod Mm) + (∫ x, C₂ * (H₂ ∘ p) x ∂Q.prod Mm) :=
      integral_add (h₁''.const_mul C₁) (h₂''.const_mul C₂)
    have hSub : (∫ x, (C₁ * (H₁ ∘ p) x + C₂ * (H₂ ∘ p) x) - a * ((F ∘ p) x - g * (J ∘ p) x) ∂Q.prod Mm) =
        (∫ x, C₁ * (H₁ ∘ p) x + C₂ * (H₂ ∘ p) x ∂Q.prod Mm) -
        (∫ x, a * ((F ∘ p) x - g * (J ∘ p) x) ∂Q.prod Mm) :=
      integral_sub ((h₁''.const_mul C₁).add (h₂''.const_mul C₂)) ((hF''.sub (hJ''.const_mul g)).const_mul a)
    have hSub' : (∫ x, (F ∘ p) x - g * (J ∘ p) x ∂Q.prod Mm) =
        (∫ x, (F ∘ p) x ∂Q.prod Mm) - ∫ x, g * (J ∘ p) x ∂Q.prod Mm :=
      integral_sub hF'' (hJ''.const_mul g)
    rw [hSub, hAdd, integral_const_mul, integral_const_mul, integral_const_mul, hSub', integral_const_mul,
      integral_prod _ h₁'', integral_prod _ h₂'', integral_prod _ hF'', integral_prod _ hJ'']
    let Clip := {t : ℝ | clampedPotential B strength ε (reconstructedGaussianNoise (noise,t)) ≠
      rawPotential strength ε (reconstructedGaussianNoise (noise,t))}
    have hClip : MeasurableSet Clip :=
      (continuous_reconstructedGaussianNoise.measurable.comp (measurable_const.prodMk measurable_id))
        (measurableSet_physicalPotentialClipped hB strength ε)
    have hClipEq (t : ℝ) : (∫ u, (H₁ ∘ p) (t,u) ∂Mm) = Clip.indicator (1 : ℝ → ℝ) t := by
      have hEq (u : ∀ i, Fin (k i) → ℝ) : (H₁ ∘ p) (t,u) = Clip.indicator (1 : ℝ → ℝ) t := by
        by_cases ht : t ∈ Clip
        · rw [indicator_of_mem ht]
          exact indicator_of_mem (show p (t,u) ∈ T from ht) _
        · rw [indicator_of_not_mem ht]
          exact indicator_of_not_mem (show p (t,u) ∉ T from ht) _
      simp_rw [hEq]
      simp [Measure.real_def]
    let ss := screeningLocationStagesAtCounts q k centers
    let U₀ := constantGaussianScreeningInitial hB strength ε counterterm noise
    have hCostEq (t : ℝ) : (∫ u, (H₂ ∘ p) (t,u) ∂Mm) = screeningLocationRareDerivativeCost m hm K t ss U₀ :=
      integral_countedGaussianMarks_physicalRareCountPath_toReal m hm K hB strength ε counterterm q k centers noise t
    have hObsEq (t : ℝ) : (∫ u, (F ∘ p) (t,u) ∂Mm) = t * ∫ u, physicalTerminalConstantObservation m τ hm hτ A (p (t,u)) ∂Mm := by
      exact integral_const_mul _ _
    simp_rw [hClipEq, hCostEq, hObsEq]
    rw [integral_indicator_one hClip]
    have hApprox := abs_gaussianReal_integral_counted_terminalConstant_sub_marked_le hm hτ hτm hB hg hD
      counterterm q k centers noise hδ (hGap k centers noise)
    rcases ha with rfl | rfl
    · simpa only [one_mul, sub_nonneg] using (le_abs_self _).trans hApprox
    · simpa only [neg_mul, one_mul, sub_nonneg] using (neg_le_abs _).trans hApprox
  have hPlus := hSign 1 (Or.inl rfl)
  have hMinus := hSign (-1) (Or.inr rfl)
  have hFI : Integrable F ν := hI.1
  have hJI : Integrable J ν := hI.2
  have hE (a : ℝ) : (∫ p, H p - a * (F p - g * J p) ∂ν) =
      (∫ p, H p ∂ν) - a * ((∫ p, F p ∂ν) - g * ∫ p, J p ∂ν) := by
    calc
      _ = (∫ p, H p ∂ν) - ∫ p, a * (F p - g * J p) ∂ν :=
        integral_sub hHI ((hFI.sub (hJI.const_mul g)).const_mul a)
      _ = (∫ p, H p ∂ν) - a * ((∫ p, F p ∂ν) - ∫ p, g * J p ∂ν) := by
        rw [integral_const_mul, show (∫ p, F p - g * J p ∂ν) = _ from integral_sub hFI (hJI.const_mul g)]
      _ = _ := by rw [integral_const_mul]
  rw [hE] at hPlus hMinus
  have hAbs : |(∫ p, F p ∂ν) - g * ∫ p, J p ∂ν| ≤ ∫ p, H p ∂ν := by
    exact abs_le.mpr ⟨by linarith only [hMinus], by linarith only [hPlus]⟩
  have hFin : (∫⁻ p, R p ∂ν) ≠ ⊤ := by
    have h := lintegral_physicalScreeningRareCountOnProduct_le_sum (P.prod Q) m hm K U q L (fun _ ↦ 1)
      (fun i x ↦ prob_le_one)
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ by simp) h
  have hHeq : (∫ p, H p ∂ν) = C₁ * ν.real T + C₂ * (∫⁻ p, R p ∂ν).toReal := by
    change (∫ p, C₁ * H₁ p + C₂ * H₂ p ∂ν) = _
    rw [integral_add (hH₁I.const_mul C₁) (hH₂I.const_mul C₂), integral_const_mul, integral_const_mul]
    congr 1
    · congr 1
      exact integral_indicator_one hT
    · congr 1
      exact integral_toReal hRM.aemeasurable (ae_lt_top hRM hFin)
  exact hAbs.trans_eq hHeq

theorem ae_physicalGaussianScreening_terminalGap_of_supported_history
    {n : ℕ} {m r B strength ε δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hB : 0 ≤ B)
    (counterterm L : ℝ) (q : Fin n → ScreeningRadius) (P : Measure C(UnitTorus, ℂ)) [IsProbabilityMeasure P]
    (hGap : ∀ (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts q k c
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        physicalScreeningGapAt m hm hr δ ((A b).operator t)) :
    let U := physicalGaussianScreeningInitial hB strength ε counterterm
    let A := physicalScreeningOnProduct m hm U q
    ∀ᵐ p ∂physicalScreeningProductLaw (P.prod (gaussianReal 0 1)) L q,
      physicalScreeningGapAt m hm hr δ (A.operator p) := by
  intro U A
  let S := {p | physicalScreeningGapAt m hm hr δ (A.operator p)}
  have hS : MeasurableSet S := measurableSet_physicalScreeningGapAt hm hr A
  apply ae_of_poissonSchedule_fixed_centres (P.prod (gaussianReal 0 1)) L q S hS
  intro k p c
  let ss := screeningLocationStagesAtCounts q k c
  let U₀ := constantGaussianScreeningInitial hB strength ε counterterm p.1
  let M := (i : Fin n) → Fin (k i) → ℝ
  let S' : Set M := {u | (p,unitTorusPoissonScheduleAtCounts k c u) ∈ S}
  have hMS : MeasurableSet S' := (measurable_const.prodMk
    ((measurable_unitTorusPoissonScheduleAtCounts k).comp ((measurable_const (a := c)).prodMk measurable_id))) hS
  have hPres := measurePreserving_screeningLocationMarksAtCounts q k c
  change ∀ᵐ u ∂(Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark), u ∈ S'
  rw [← hPres.map_eq]
  apply (ae_map_iff hPres.measurable.aemeasurable hMS).2
  filter_upwards [ae_screeningLocationHistoryWeight_realized_ne_zero m hm p.2 ss U₀] with u hu
  change physicalScreeningGapAt m hm hr δ (A.operator (p,unitTorusPoissonScheduleAtCounts k c
    (screeningLocationMarksAtCounts q k c u)))
  have hOp : A.operator (p,unitTorusPoissonScheduleAtCounts k c (screeningLocationMarksAtCounts q k c u)) =
      (physicalScreeningPath m hm U₀ (screeningLocationMarkedSteps ss u)).operator p.2 :=
    physicalScreeningOnProduct_operator_countedGaussianMarks m hm hB strength ε counterterm q k c u p.1 p.2
  rw [hOp, screeningLocationMarkedSteps_operator_eq_realizedHistory]
  exact hGap k c p.1 (realizedScreeningLocationHistory m hm p.2 ss U₀ u) p.2 hu

theorem integrable_physicalGaussianTerminalConstant_of_ae_gap
    {n : ℕ} {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hrm : r ^ 2 * m ≤ 1) (hδ : 0 < δ)
    (P : Measure C(UnitTorus, ℂ)) [IsProbabilityMeasure P] (L : ℝ) (q : Fin n → ScreeningRadius)
    (A : ScreeningPotentialSection ((C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate)))
    (hGap : ∀ᵐ p ∂physicalScreeningProductLaw (P.prod (gaussianReal 0 1)) L q,
      physicalScreeningGapAt m hm hr δ (A.operator p)) :
    let τ := r ^ 2
    let hτ := pow_pos hr 2
    let ν := physicalScreeningProductLaw (P.prod (gaussianReal 0 1)) L q
    Integrable (fun p ↦ p.1.2 * physicalTerminalConstantObservation m τ hm hτ A p) ν ∧
      Integrable (physicalTerminalConstantMarked m τ hm hτ A) ν := by
  intro τ hτ ν
  let Q := gaussianReal 0 1
  let D := δ⁻¹
  let f := torusOperatorMode 1 (0 : Grid 4)
  let K := cutoffGreen m τ hm hτ
  let F := physicalTerminalConstantObservation m τ hm hτ A
  let J := physicalTerminalConstantMarked m τ hm hτ A
  let z (p : (C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate)) := p.1.2
  have hzM : Measurable z := measurable_snd.comp measurable_fst
  let N := Measure.pi fun i : Fin n ↦ poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin n, IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)) :=
    fun _ ↦ inferInstance
  letI : IsProbabilityMeasure N := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure ν := physicalScreeningProductLaw_isProbabilityMeasure (P.prod Q) L q
  have hzMap : ν.map z = Q := by
    change ((P.prod Q).prod N).map (Prod.snd ∘ Prod.fst) = Q
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hzI : Integrable z ν := by
    have h : Integrable (id : ℝ → ℝ) (ν.map z) := hzMap.symm ▸ integrable_id_standardGaussian
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hzM.aemeasurable).mp h
  have hInv : ∀ᵐ p ∂ν, IsUnit (1 - A.operator p * K) ∧ ‖screenedInverse m τ hm hτ (A.operator p)‖ ≤ D * τ := by
    filter_upwards [hGap] with p hp
    have hSym := A.operator_inner_symmetric p
    have hC : 0 < δ / τ := div_pos hδ hτ
    refine ⟨screenedFactor_isUnit_of_positive_gap hm hτ hC _ hSym hp, ?_⟩
    calc
      _ ≤ (δ / τ)⁻¹ := (screenedInverse_of_positive_gap hm hτ hC _ hSym hp).2
      _ = D * τ := by rw [inv_div, div_eq_mul_inv, mul_comm]
  constructor
  · refine (hzI.abs.const_mul (2 * (2 * D + 1) / τ)).mono'
      (hzM.mul (measurable_physicalTerminalConstantObservation m τ hm hτ A)).aestronglyMeasurable ?_
    filter_upwards [hInv] with p hp
    change ‖z p * F p‖ ≤ (2 * (2 * D + 1) / τ) * |z p|
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_effectivePotential_constant_mode_le hm hτ hrm hp.1 hp.2) (abs_nonneg _)
  · refine (integrable_const ((2 * D) ^ 2)).mono'
      (measurable_physicalTerminalConstantMarked m τ hm hτ A).aestronglyMeasurable ?_
    filter_upwards [hInv] with p hp
    let v := (1 + K * effectivePotential K (A.operator p) : UnitTorusOperator) f
    have hJ : J p = ‖v‖ ^ 2 := effectiveMarked_quadratic_eq_norm_propagated hm hτ _ hp.1
      (A.operator_inner_symmetric p) f
    change ‖J p‖ ≤ (2 * D) ^ 2
    rw [hJ, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_terminal_propagated_constant_le hm hτ hrm hp.1 hp.2) 2

theorem abs_integral_physicalGaussianTerminalConstant_sub_marked_le_of_supported_gap
    {n : ℕ} {m r B strength ε δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hrm : r ^ 2 * m ≤ 1) (hB : 0 ≤ B)
    (hg : coupling strength ε ≠ 0) (hδ : 0 < δ) (counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (P : Measure C(UnitTorus, ℂ)) [IsProbabilityMeasure P] (hδStages : ∀ i, 0 < (q i).delta)
    (hGap : ∀ (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts q k c
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        physicalScreeningGapAt m hm hr δ ((A b).operator t)) :
    let U := physicalGaussianScreeningInitial hB strength ε counterterm
    let A := physicalScreeningOnProduct m hm U q
    let ν := physicalScreeningProductLaw (P.prod (gaussianReal 0 1)) L q
    let τ := r ^ 2
    let hτ := pow_pos hr 2
    let g := coupling strength ε
    let K : ℝ≥0 := ⟨|g|, abs_nonneg _⟩
    |(∫ p, p.1.2 * physicalTerminalConstantObservation m τ hm hτ A p ∂ν) -
      g * (∫ p, physicalTerminalConstantMarked m τ hm hτ A p ∂ν)| ≤
      (8 * (δ⁻¹) ^ 2 * |g|) * ν.real (physicalGaussianTerminalClip B strength ε) + (2 * (2 * (2 * δ⁻¹ + 1) / τ)) *
        (∫⁻ p, physicalScreeningRareCountOnProduct m hm K U q p ∂ν).toReal := by
  intro U A ν τ hτ g K
  have hAe := ae_physicalGaussianScreening_terminalGap_of_supported_history hm hr hB counterterm L q P hGap
  have hI := integrable_physicalGaussianTerminalConstant_of_ae_gap hm hr hrm hδ P L q A hAe
  refine abs_integral_physicalGaussianTerminalConstant_sub_marked_le hm hτ hrm hB hg (inv_pos.mpr hδ)
    counterterm L q P hδStages ?_ hI
  intro k c noise ss₀ U₀ A₀ b t hb v
  have h := hGap k c noise b t hb v
  have hScale : (δ⁻¹ * τ)⁻¹ = δ / τ := by field_simp [hδ.ne', hτ.ne']
  rw [hScale]
  exact h

end
end FixedMass
