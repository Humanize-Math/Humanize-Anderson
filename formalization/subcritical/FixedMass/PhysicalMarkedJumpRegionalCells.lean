import FixedMass.PhysicalMarkedJumpLocality
import FixedMass.RegionalScreeningPrefix
import FixedMass.RegionalScreeningObservableMoments

/-! Conditional averaging of the actual marked last-jump cell.
Both endpoints are reconstructed from the same regional input pair. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def regionalMarkedLastJumpCellObservable {m B ε α ρ : ℝ} {n : ℕ}
    (hm : 0 < m) (hB : 0 ≤ B) (hα : 0 < α) (hρ : 0 < ρ)
    (strength C₀ : ℝ) (q : Fin (n+1) → ScreeningRadius)
    (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ)
    (p : ScreeningRegionalInput (n+1) × ScreeningRegionalInput (n+1)) : ℝ :=
  let U₀ := physicalRegionalScreeningPrefixReconstruction hm hB strength ε C₀ q C hC
  let U₁ := physicalRegionalScreeningReconstruction m hm hB strength ε C₀ q C hC
  let Q := physicalMarkedLastJumpKernel hm hρ (mul_pos hα (sq_pos_of_pos hρ)) U₀ U₁
  physicalKernelSourceCellPairing (fun z ↦ (Q z).re) ψ S p/a

private theorem measurable_regionalMarkedLastJumpCellObservable {m B ε α ρ : ℝ} {n : ℕ}
    (hm : 0 < m) (hB : 0 ≤ B) (hα : 0 < α) (hρ : 0 < ρ)
    (strength C₀ : ℝ) (q : Fin (n+1) → ScreeningRadius)
    (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ) :
    Measurable (regionalMarkedLastJumpCellObservable (ε := ε) hm hB hα hρ strength C₀ q C hC ψ S a) :=
  (measurable_physicalKernelSourceCellPairing _
    (Complex.continuous_re.measurable.comp
      (measurable_physicalMarkedLastJumpKernel hm hρ (mul_pos hα (sq_pos_of_pos hρ)) _ _)) ψ S).div_const a

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

def regionalPhysicalMarkedLastJumpCellAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α ρ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hρ : 0 < ρ)
    (strength C₀ L : ℝ) (q : Fin (n+1) → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ) : ScreeningRegionalInput (n+1) → ℝ :=
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  regionalProductAverage (μ.map O) (regionalMarkedLastJumpCellObservable (ε := ε) hm hB hα hρ strength C₀ q C hC ψ S a)

theorem measurable_regionalPhysicalMarkedLastJumpCellAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α ρ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hρ : 0 < ρ)
    (strength C₀ L : ℝ) (q : Fin (n+1) → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ) :
    Measurable (regionalPhysicalMarkedLastJumpCellAverage φ W hm hB hε hα hρ strength C₀ L q E A hA C hC ψ S a) := by
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  letI : IsProbabilityMeasure (μ.map O) := isProbabilityMeasure_map hO.aemeasurable
  exact measurable_regionalProductAverage (ν := μ.map O) _
    (measurable_regionalMarkedLastJumpCellObservable hm hB hα hρ strength C₀ q C hC ψ S a)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_regionalPhysicalMarkedLastJumpCellAverage_error_and_moments {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧ ∀ {n : ℕ} (φ : UnitTorusMollifier)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε ρ R M : ℝ}
      [Fact (0 < (1 : ℝ)/ρ)] (hB : 0 ≤ B) (hε : 0 < ε) (hρ : 0 < ρ),
      ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ρ ≤ R/(32*Real.pi) →
      ∀ (strength C₀ L : ℝ) (q : Fin (n+1) → ScreeningRadius) (z : UnitTorus),
      R+screeningScheduleInputReach q ≤ M →
      ∀ [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A),
      Metric.closedBall z (M+ε*φ.radius) ⊆ A →
      ∀ (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)),
      (∀ i, Metric.closedBall z M ⊆ C i) →
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hB strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U₀.operator p)) →
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U₁.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus), MeasurableSet S →
      S ⊆ Metric.closedBall z (ρ/2) →
      ∀ {w a : ℝ}, 0 ≤ w → 0 < a → (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      let I := screeningRegionalInput φ W hε (Metric.closedBall z M) A hA C
      let G := regionalPhysicalMarkedLastJumpCellAverage φ W hm hB hε hα hρ strength C₀ L q
        (Metric.closedBall z M) A hA C hC ψ S a ∘ I
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let Q := physicalMarkedLastJumpKernel hm hρ ht U₀ U₁
      let F (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
        physicalKernelSourceCellPairing (fun z ↦ (Q z).re) ψ S p/a
      Integrable F μ →
      (∫ p, G p ∂μ) = (∫ p, F p ∂μ) ∧
      (∀ᵐ p ∂μ, |F p-G p| ≤ w*B₀*ρ^4*Real.exp (-(γ*(R/ρ)))/a) ∧
      ∀ k : ℕ, Integrable (fun p ↦ |F p|^k) μ →
        Integrable (fun p ↦ |G p|^k) μ ∧ (∫ p, |G p|^k ∂μ) ≤ ∫ p, |F p|^k ∂μ := by
  obtain ⟨B₀,γ,hB₀,hγ,hLocal⟩ := exists_physicalMarkedLastJumpSourceCell_locality hm hδ hα
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro n φ W B ε ρ R M _ hB hε hρ h₁ hπ hTime hRadius strength C₀ L q z hReach
    _ A hA hGauss C hC hMark μ U U₀ U₁ hGap₀ hGap₁ ψ S hS hSball w a hw ha hψ I G ht Q F hInt
  let E := Metric.closedBall z M
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hI : Measurable I := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  let μ₀ := μ.map I
  let μ₁ := μ.map O
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map hO.aemeasurable
  let J := fun p ↦ (I p,O p)
  have hJ : Measurable J := hI.prodMk hO
  have hInd : IndepFun I O μ := indepFun_screeningRegionalInput_compl φ W hε E A hA L q C hC
  have hLaw : μ.map J = μ₀.prod μ₁ :=
    (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hO.aemeasurable).mp hInd
  let V₀ := physicalRegionalScreeningPrefixReconstruction hm hB strength ε C₀ q C hC
  let V₁ := physicalRegionalScreeningReconstruction m hm hB strength ε C₀ q C hC
  let F' := regionalMarkedLastJumpCellObservable (ε := ε) hm hB hα hρ strength C₀ q C hC ψ S a
  have hF' : Measurable F' := measurable_regionalMarkedLastJumpCellObservable hm hB hα hρ strength C₀ q C hC ψ S a
  have hEq : F =ᵐ[μ] fun p ↦ F' (I p,O p) := by
    filter_upwards [physicalScreeningPrefix_operator_eq_reconstruction
      φ W hm hB hε strength C₀ L q E A hA C hC,physicalScreening_operator_eq_reconstruction
      φ W m hm hB hε strength C₀ L q E A hA C hC] with p hp₀ hp₁
    change U₀.operator p = V₀.operator (I p,O p) at hp₀
    change U₁.operator p = V₁.operator (I p,O p) at hp₁
    simp only [F,Q,F',regionalMarkedLastJumpCellObservable,physicalKernelSourceCellPairing,
      physicalMarkedLastJumpKernel,hp₀,hp₁] <;> rfl
  have hInt' : Integrable F' (μ₀.prod μ₁) := by
    rw [← hLaw,integrable_map_measure hF'.aestronglyMeasurable hJ.aemeasurable]
    exact hInt.congr hEq
  have hGap₀' : ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hρ δ (V₀.operator p) :=
    physicalRegionalScreeningPrefixReconstruction_ae_gap φ W hm hB hε hρ strength C₀ L q E A hA C hC hGap₀
  have hGap₁' : ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hρ δ (V₁.operator p) :=
    physicalRegionalScreeningReconstruction_ae_gap φ W hm hρ hB hε strength C₀ L q E A hA C hC hGap₁
  have hAgree₀ : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, ∀ v ∈ Metric.closedBall z R,
      V₀.value ((x,y'),v) = V₀.value ((x,y),v) :=
    physicalRegionalScreeningPrefixReconstruction_eq_on_ball φ W hm hB hε strength C₀ L q z hReach A hA
      hGauss C hC hMark
  have hAgree₁ : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, ∀ v ∈ Metric.closedBall z R,
      V₁.value ((x,y'),v) = V₁.value ((x,y),v) :=
    physicalRegionalScreeningReconstruction_eq_on_ball φ W m hm hB hε strength C₀ L q z hReach A hA hGauss C hC
      (fun i ↦ (Metric.closedBall_subset_closedBall
        ((add_le_add_left (screeningScheduleCentreReach_le_inputReach q i) R).trans hReach)).trans (hMark i))
  let d := w*B₀*ρ^4*Real.exp (-(γ*(R/ρ)))/a
  have hV : (volume : Measure UnitTorus).real S ≤ ρ^4 := by
    have h := unitTorus_measureReal_closedBall_le z (show 0 ≤ ρ/2 by positivity)
    exact (measureReal_mono hSball).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using h)
  have hOsc : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, |F' (x,y)-F' (x,y')| ≤ d := by
    filter_upwards [hAgree₀,hAgree₁,Measure.ae_ae_of_ae_prod hGap₀',Measure.ae_ae_of_ae_prod hGap₁']
      with x hx₀ hx₁ hGapx₀ hGapx₁
    filter_upwards [hx₀,hx₁,hGapx₀,hGapx₁] with y hy₀ hy₁ hGapy₀ hGapy₁
    filter_upwards [hy₀,hy₁,hGapx₀,hGapx₁] with y' hy'₀ hy'₁ hGapy'₀ hGapy'₁
    have h₀ (b : Bool) : physicalScreeningGapAt m hm hρ δ ((if b then V₁ else V₀).operator (x,y)) := by
      cases b
      · exact hGapy₀
      · exact hGapy₁
    have h₁' (b : Bool) : physicalScreeningGapAt m hm hρ δ ((if b then V₁ else V₀).operator (x,y')) := by
      cases b
      · exact hGapy'₀
      · exact hGapy'₁
    have hA (b : Bool) : ∀ᵐ v ∂(volume : Measure UnitTorus), v ∈ Metric.closedBall z R →
        (if b then V₁ else V₀).value ((x,y'),v) = (if b then V₁ else V₀).value ((x,y),v) := by
      cases b
      · exact ae_of_all _ hy'₀
      · exact ae_of_all _ hy'₁
    dsimp only [F',regionalMarkedLastJumpCellObservable,d]
    rw [← sub_div,abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right (hLocal hρ h₁ hπ hTime hRadius z S hS hSball hV
      V₀ V₁ (x,y) (x,y') h₀ h₁' hA ψ hw hψ) ha.le
  obtain ⟨_,hCond,hError⟩ := regionalProductAverage_pullback hI hO hInd hF' hEq hInt'
    (ae_abs_sub_regionalProductAverage_le F' hF' hInt' d hOsc)
  refine ⟨?_,hError,fun k hM ↦ regionalProductAverage_pullback_abs_pow_le hI hO hInd hF' hEq hInt hM⟩
  simpa only [preimage_univ,Measure.restrict_univ] using hCond univ MeasurableSet.univ

end FixedMass
