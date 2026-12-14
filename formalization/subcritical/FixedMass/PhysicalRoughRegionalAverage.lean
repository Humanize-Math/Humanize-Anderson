import FixedMass.PhysicalRoughLocalAgreement
import FixedMass.RegionalScreeningObservableMoments

/-! Conditional averaging of an actual rough supremum on its local
Gaussian and Poisson inputs. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem abs_physicalRoughKernelSupremum_sub_le {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (V W : UnitTorusOperator) (x : UnitTorus) :
    |physicalRoughKernelSupremum ht r V x-physicalRoughKernelSupremum ht r W x| ≤
      physicalRoughKernelSupremum ht r (V-W) x := by
  let R (A : UnitTorusOperator) := physicalRoughKernelSupremum ht r A x
  have hNeg (A : UnitTorusOperator) : R (-A) = R A := by
    have h (A : UnitTorusOperator) (a b : UnitTorus) :
        physicalRoughKernelEnvelope ht r (-A) a b = physicalRoughKernelEnvelope ht r A a b := by
      simp [physicalRoughKernelEnvelope,physicalHeatSmoothedKernel,ContinuousLinearMap.neg_apply,inner_neg_right]
    apply le_antisymm
    · apply (physicalRoughKernelSupremum_le_iff ht hr (-A) x).2
      intro a ha b
      rw [h A a b]
      exact (physicalRoughKernelSupremum_le_iff ht hr A x).1 le_rfl a ha b
    · apply (physicalRoughKernelSupremum_le_iff ht hr A x).2
      intro a ha b
      rw [← h A a b]
      exact (physicalRoughKernelSupremum_le_iff ht hr (-A) x).1 le_rfl a ha b
  have hLe (A B : UnitTorusOperator) : R A ≤ R (A-B)+R B := by
    have h := physicalRoughKernelSupremum_sub_le ht hr (A-B) (-B) x
    change R (A-B- -B) ≤ R (A-B)+R (-B) at h
    rwa [sub_neg_eq_add,sub_add_cancel,hNeg] at h
  rw [abs_le]
  constructor
  · have h := hLe W V
    rw [show W-V = -(V-W) by abel,hNeg] at h
    linarith only [h]
  · linarith only [hLe V W]

private def regionalRoughSupremumObservable {m B ε α r : ℝ} {n : ℕ}
    (hm : 0 < m) (hB : 0 ≤ B) (hα : 0 < α) (hr : 0 < r)
    (strength C₀ : ℝ) (q : Fin n → ScreeningRadius)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (z : UnitTorus) (p : ScreeningRegionalInput n × ScreeningRegionalInput n) : ℝ :=
  let U := physicalRegionalScreeningReconstruction m hm hB strength ε C₀ q C hC
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos hr)) r (effectivePotential K (U.operator p)) z

private theorem measurable_regionalRoughSupremumObservable {m B ε α r : ℝ} {n : ℕ}
    (hm : 0 < m) (hB : 0 ≤ B) (hα : 0 < α) (hr : 0 < r)
    (strength C₀ : ℝ) (q : Fin n → ScreeningRadius)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) (z : UnitTorus) :
    Measurable (regionalRoughSupremumObservable (ε := ε) hm hB hα hr strength C₀ q C hC z) := by
  let U := physicalRegionalScreeningReconstruction m hm hB strength ε C₀ q C hC
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let V (p : ScreeningRegionalInput n × ScreeningRegionalInput n) := effectivePotential K (U.operator p)
  have hV (f : UnitTorusL2) : Measurable (fun p ↦ V p f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  exact measurable_physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos hr)) hr V hV z

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

def regionalPhysicalRoughSupremumAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength C₀ L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) (z : UnitTorus) : ScreeningRegionalInput n → ℝ :=
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  regionalProductAverage (μ.map O) (regionalRoughSupremumObservable (ε := ε) hm hB hα hr strength C₀ q C hC z)

theorem measurable_regionalPhysicalRoughSupremumAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength C₀ L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) (z : UnitTorus) :
    Measurable (regionalPhysicalRoughSupremumAverage φ W hm hB hε hα hr strength C₀ L q E A hA C hC z) := by
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  letI : IsProbabilityMeasure (μ.map O) := isProbabilityMeasure_map hO.aemeasurable
  exact measurable_regionalProductAverage (ν := μ.map O) _
    (measurable_regionalRoughSupremumObservable hm hB hα hr strength C₀ q C hC z)

end

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_regionalPhysicalRoughSupremumAverage_error_and_moments {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {n : ℕ} (φ : UnitTorusMollifier)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε r R M : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 → r ≤ R/(64*Real.pi) →
      ∀ (strength C₀ L : ℝ) (q : Fin n → ScreeningRadius) (z : UnitTorus),
      R+screeningScheduleInputReach q ≤ M →
      ∀ [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A),
      Metric.closedBall z (M+ε*φ.radius) ⊆ A →
      ∀ (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)),
      (∀ i, Metric.closedBall z M ⊆ C i) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      let I := screeningRegionalInput φ W hε (Metric.closedBall z M) A hA C
      let G := regionalPhysicalRoughSupremumAverage φ W hm hB hε hα hr strength C₀ L q
        (Metric.closedBall z M) A hA C hC z ∘ I
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let F (p : Ω × (Fin n → UnitTorusCandidate)) :=
        physicalRoughKernelSupremum ht r (effectivePotential K (U.operator p)) z
      (∀ᵐ p ∂μ, |F p-G p| ≤ B₀*Real.exp (-(γ*(R/r)))) ∧
      ∀ k : ℕ, Integrable (fun p ↦ |F p|^k) μ ∧ Integrable (fun p ↦ |G p|^k) μ ∧
        (∫ p, |G p|^k ∂μ) ≤ ∫ p, |F p|^k ∂μ := by
  obtain ⟨B₀,γ,hB₀,hγ,hLocal⟩ := exists_physicalRoughKernelSupremum_local_agreement hm hδ hα
  obtain ⟨D,hD,hCap⟩ := exists_physicalRoughKernelEnvelope_le_of_gap hm hδ hα
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro Ω _ P _ n φ W B ε r R M hB hε hr h₁ hπ hTime hRadius strength C₀ L q z hReach
    _ A hA hGauss C hC hMark μ U hGap I G ht K F
  let E := Metric.closedBall z M
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hI : Measurable I := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  let μ₀ := μ.map I
  let μ₁ := μ.map O
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map hO.aemeasurable
  have hInd : IndepFun I O μ := indepFun_screeningRegionalInput_compl φ W hε E A hA L q C hC
  have hLaw : μ.map (fun p => (I p,O p)) = μ₀.prod μ₁ :=
    (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hO.aemeasurable).mp hInd
  let V := physicalRegionalScreeningReconstruction m hm hB strength ε C₀ q C hC
  let F' := regionalRoughSupremumObservable (ε := ε) hm hB hα hr strength C₀ q C hC z
  have hF' : Measurable F' := measurable_regionalRoughSupremumObservable hm hB hα hr strength C₀ q C hC z
  have hF : Measurable F := measurable_physicalRoughKernelSupremum ht hr _ (fun f =>
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f) z
  have hFn (k : ℕ) : Integrable (fun p => |F p|^k) μ := by
    refine (integrable_const (D^k)).mono' (hF.abs.pow_const k).aestronglyMeasurable ?_
    filter_upwards [hGap] with p hp
    have hBound : F p ≤ D := (physicalRoughKernelSupremum_le_iff ht hr _ z).2 (fun a _ b =>
      hCap hr h₁ hπ hTime U p hp a b)
    have h₀ : 0 ≤ F p := physicalRoughKernelSupremum_nonneg ht hr _ z
    rw [abs_of_nonneg h₀,Real.norm_of_nonneg (pow_nonneg h₀ _)]
    exact pow_le_pow_left₀ h₀ hBound k
  have hInt : Integrable F μ := (integrable_norm_iff hF.aestronglyMeasurable).1
    (by simpa only [Real.norm_eq_abs,pow_one] using hFn 1)
  have hEq : F =ᵐ[μ] fun p => F' (I p,O p) := by
    filter_upwards [physicalScreening_operator_eq_reconstruction φ W m hm hB hε strength C₀ L q E A hA C hC]
      with p hp
    change U.operator p = V.operator (I p,O p) at hp
    change physicalRoughKernelSupremum ht r (effectivePotential K (U.operator p)) z =
      physicalRoughKernelSupremum ht r (effectivePotential K (V.operator (I p,O p))) z
    rw [hp]
  have hInt' : Integrable F' (μ₀.prod μ₁) := by
    rw [← hLaw,integrable_map_measure hF'.aestronglyMeasurable (hI.prodMk hO).aemeasurable]
    exact hInt.congr hEq
  have hGap' : ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hr δ (V.operator p) :=
    physicalRegionalScreeningReconstruction_ae_gap φ W hm hr hB hε strength C₀ L q E A hA C hC hGap
  have hAgree : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, ∀ v ∈ Metric.closedBall z R,
      V.value ((x,y'),v) = V.value ((x,y),v) :=
    physicalRegionalScreeningReconstruction_eq_on_ball φ W m hm hB hε strength C₀ L q z hReach A hA hGauss C hC
      (fun i ↦ (Metric.closedBall_subset_closedBall
        ((add_le_add_left (screeningScheduleCentreReach_le_inputReach q i) R).trans hReach)).trans (hMark i))
  let e := B₀*Real.exp (-(γ*(R/r)))
  have hOsc : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, |F' (x,y)-F' (x,y')| ≤ e := by
    filter_upwards [hAgree,Measure.ae_ae_of_ae_prod hGap'] with x hx hGapx
    filter_upwards [hx,hGapx] with y hy hGapy
    filter_upwards [hy,hGapx] with y' hy' hGapy'
    change |physicalRoughKernelSupremum ht r (effectivePotential K (V.operator (x,y))) z-
      physicalRoughKernelSupremum ht r (effectivePotential K (V.operator (x,y'))) z| ≤ e
    apply (abs_physicalRoughKernelSupremum_sub_le ht hr _ _ z).trans
    simpa only [e,neg_mul] using
      hLocal hr h₁ hπ hTime hRadius V V (x,y) (x,y') hGapy hGapy' z (ae_of_all _ hy')
  obtain ⟨_,_,hError⟩ := regionalProductAverage_pullback hI hO hInd hF' hEq hInt'
    (ae_abs_sub_regionalProductAverage_le F' hF' hInt' e hOsc)
  exact ⟨hError,fun k => ⟨hFn k,regionalProductAverage_pullback_abs_pow_le hI hO hInd hF' hEq hInt (hFn k)⟩⟩

end FixedMass
