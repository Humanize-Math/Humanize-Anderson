import FixedMass.PhysicalMarkedStateCellPairing
import FixedMass.RegionalScreeningObservableMoments

/-! Conditional averages of genuine marked starting cells. The averaging
uses the original Gaussian and Poisson factors and preserves the mean. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance physicalMarkedStateRegionalUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

def regionalPhysicalMarkedStateCellAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α ρ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hρ : 0 < ρ)
    (strength C L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (H : Fin n → Set UnitTorus) (hH : ∀ i, MeasurableSet (H i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ) : ScreeningRegionalInput n → ℝ :=
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i => (H i)ᶜ)
  let U := physicalRegionalScreeningReconstruction m hm hB strength ε C q H hH
  regionalProductAverage (μ.map O) (fun p => physicalMarkedStateCellPairing hm hρ hα U ψ S p / a)

theorem measurable_regionalPhysicalMarkedStateCellAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α ρ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hρ : 0 < ρ)
    (strength C L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (H : Fin n → Set UnitTorus) (hH : ∀ i, MeasurableSet (H i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ) :
    Measurable (regionalPhysicalMarkedStateCellAverage φ W hm hB hε hα hρ strength C L q E A hA H hH ψ S a) := by
  let U := physicalRegionalScreeningReconstruction m hm hB strength ε C q H hH
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i => (H i)ᶜ)
  have hO : Measurable O :=
    measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i => (hH i).compl)
  letI : IsProbabilityMeasure (μ.map O) := isProbabilityMeasure_map hO.aemeasurable
  let F (p : ScreeningRegionalInput n × ScreeningRegionalInput n) :=
    physicalMarkedStateCellPairing hm hρ hα U ψ S p / a
  change Measurable (regionalProductAverage (μ.map O) F)
  exact measurable_regionalProductAverage (ν := μ.map O) F
    ((measurable_physicalMarkedStateCellPairing hm hρ hα U ψ S).div_const a)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem exists_regionalPhysicalMarkedStateCellAverage_error_and_moments {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε ρ R M : ℝ} [Fact (0 < (1:ℝ)/ρ)] (hB : 0 ≤ B) (hε : 0 < ε) (hρ : 0 < ρ),
      ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ρ ≤ R/(32*Real.pi) →
      ∀ (strength C L : ℝ) (q : Fin n → ScreeningRadius) (z : UnitTorus),
      R+screeningScheduleInputReach q ≤ M →
      ∀ [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A),
      Metric.closedBall z (M+ε*φ.radius) ⊆ A →
      ∀ (H : Fin n → Set UnitTorus) (hH : ∀ i, MeasurableSet (H i)),
      (∀ i, Metric.closedBall z (R+screeningScheduleCentreReach q i) ⊆ H i) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus), MeasurableSet S →
      S ⊆ Metric.closedBall z (ρ/2) →
      ∀ {w a : ℝ}, 0 ≤ w → 0 < a → (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      let I := screeningRegionalInput φ W hε (Metric.closedBall z M) A hA H
      let G := regionalPhysicalMarkedStateCellAverage φ W hm hB hε hα hρ strength C L q
        (Metric.closedBall z M) A hA H hH ψ S a ∘ I
      let F (p : Ω × (Fin n → UnitTorusCandidate)) := physicalMarkedStateCellPairing hm hρ hα U ψ S p / a
      Integrable F μ →
      ((∫ p,G p ∂μ) = ∫ p,F p ∂μ) ∧
      (∀ᵐ p ∂μ, |F p-G p| ≤ w*B₀*ρ^4*Real.exp (-γ*(R/ρ))/a) ∧
      ∀ k : ℕ, Integrable (fun p => |F p|^k) μ →
        Integrable (fun p => |G p|^k) μ ∧ (∫ p,|G p|^k ∂μ) ≤ ∫ p,|F p|^k ∂μ := by
  obtain ⟨B₀,γ,hB₀,hγ,hCompare⟩ := exists_physicalMarkedKernelSourceCell_locality hm hδ hα
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro n φ W B ε ρ R M _ hB hε hρ hOne hπ hTime hRadius strength C L q z hReach
    _ A hA hGauss H hH hCandidates μ U hGap ψ S hS hSub w a hw ha hψ I G F hInt
  let E := Metric.closedBall z M
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i => (H i)ᶜ)
  have hI : Measurable I := measurable_screeningRegionalInput φ W hε E A hA H hH
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i => (hH i).compl)
  let μ₀ := μ.map I
  let μ₁ := μ.map O
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map hO.aemeasurable
  have hInd : IndepFun I O μ := indepFun_screeningRegionalInput_compl φ W hε E A hA L q H hH
  have hLaw : μ.map (fun p => (I p,O p)) = μ₀.prod μ₁ :=
    (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hO.aemeasurable).mp hInd
  let U' := physicalRegionalScreeningReconstruction m hm hB strength ε C q H hH
  let F' (p : ScreeningRegionalInput n × ScreeningRegionalInput n) :=
    physicalMarkedStateCellPairing hm hρ hα U' ψ S p / a
  have hF' : Measurable F' := (measurable_physicalMarkedStateCellPairing hm hρ hα U' ψ S).div_const a
  have hEq : F =ᵐ[μ] fun p => F' (I p,O p) := by
    filter_upwards [physicalScreening_operator_eq_reconstruction
      φ W m hm hB hε strength C L q E A hA H hH] with p hp
    change U.operator p = U'.operator (I p,O p) at hp
    simp only [F,F',physicalMarkedStateCellPairing,physicalFullKernelCellPairing,hp]
  have hInt' : Integrable F' (μ₀.prod μ₁) := by
    rw [← hLaw,integrable_map_measure hF'.aestronglyMeasurable (hI.prodMk hO).aemeasurable]
    exact hInt.congr hEq
  have hGap' : ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hρ δ (U'.operator p) :=
    physicalRegionalScreeningReconstruction_ae_gap φ W hm hρ hB hε strength C L q E A hA H hH hGap
  have hAgree : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, ∀ v ∈ Metric.closedBall z R,
      U'.value ((x,y'),v) = U'.value ((x,y),v) :=
    physicalRegionalScreeningReconstruction_eq_on_ball φ W m hm hB hε strength C L q z hReach A hA hGauss H hH hCandidates
  let d := w*B₀*ρ^4*Real.exp (-γ*(R/ρ))/a
  have hV : (volume : Measure UnitTorus).real S ≤ ρ^4 := by
    have h := unitTorus_measureReal_closedBall_le z (show 0 ≤ ρ/2 by positivity)
    exact (measureReal_mono hSub).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using h)
  have hOsc : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, |F' (x,y)-F' (x,y')| ≤ d := by
    filter_upwards [hAgree,Measure.ae_ae_of_ae_prod hGap'] with x hx hGapx
    filter_upwards [hx,hGapx] with y hy hGapy
    filter_upwards [hy,hGapx] with y' hy' hGapy'
    dsimp only [F',d]
    rw [← sub_div,abs_div,abs_of_pos ha]
    have h := hCompare hρ hOne hπ hTime hRadius z S hS hSub hV
      U' U' (x,y) (x,y') hGapy hGapy' (ae_of_all _ hy') ψ hw hψ
    exact div_le_div_of_nonneg_right
      (by simpa only [neg_mul,physicalMarkedStateCellPairing,physicalFullKernelCellPairing,
        physicalKernelSourceCellPairing] using h) ha.le
  obtain ⟨_,hCond,hError⟩ := regionalProductAverage_pullback hI hO hInd hF' hEq hInt'
    (ae_abs_sub_regionalProductAverage_le F' hF' hInt' d hOsc)
  refine ⟨?_,hError,fun k hM => regionalProductAverage_pullback_abs_pow_le hI hO hInd hF' hEq hInt hM⟩
  simpa only [preimage_univ,Measure.restrict_univ] using hCond univ MeasurableSet.univ

end FixedMass
