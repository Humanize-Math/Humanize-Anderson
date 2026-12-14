import FixedMass.PhysicalInitialQuadraticLocality
import FixedMass.PhysicalScreeningEmptySchedule
import FixedMass.RegionalScreeningObservableMoments

/-! Conditional averaging of the exact initial quadratic observable
over the independent exterior Gaussian inputs of a physical cell. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev EmptyCandidates := Fin 0 → UnitTorusCandidate
private abbrev emptyCentreRead : Fin 0 → Set UnitTorus := Fin.elim0
private abbrev emptyCentreRead_measurable : ∀ i, MeasurableSet (emptyCentreRead i) := fun i ↦ i.elim0

private def regionalQuadraticCellObservable {m B ε α ρ : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hα : 0 < α) (hρ : 0 < ρ)
    (strength C : ℝ) (q : Fin 0 → ScreeningRadius)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ)
    (p : ScreeningRegionalInput 0 × ScreeningRegionalInput 0) : ℝ :=
  let U := physicalRegionalScreeningReconstruction m hm hB strength ε C q emptyCentreRead emptyCentreRead_measurable
  physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ
    (mul_pos hα (sq_pos_of_pos hρ)) U) ψ S p / a

private theorem measurable_regionalQuadraticCellObservable {m B ε α ρ : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hα : 0 < α) (hρ : 0 < ρ) (strength C : ℝ) (q : Fin 0 → ScreeningRadius)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ) :
    Measurable (regionalQuadraticCellObservable (ε := ε) hm hB hα hρ strength C q ψ S a) :=
  (measurable_physicalKernelSourceCellPairing _
    (measurable_physicalQuadraticCorrectionKernel hm hρ (mul_pos hα (sq_pos_of_pos hρ)) _) ψ S).div_const a

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def regionalPhysicalInitialQuadraticCellAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α ρ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hρ : 0 < ρ)
    (strength C L : ℝ) (q : Fin 0 → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ) : ScreeningRegionalInput 0 → ℝ :=
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (emptyCentreRead i)ᶜ)
  regionalProductAverage (μ.map O) (regionalQuadraticCellObservable (ε := ε) hm hB hα hρ strength C q ψ S a)

theorem measurable_regionalPhysicalInitialQuadraticCellAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α ρ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hρ : 0 < ρ)
    (strength C L : ℝ) (q : Fin 0 → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (a : ℝ) :
    Measurable (regionalPhysicalInitialQuadraticCellAverage φ W hm hB hε hα hρ strength C L q E A hA ψ S a) := by
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (emptyCentreRead i)ᶜ)
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ i.elim0)
  letI : IsProbabilityMeasure (μ.map O) := isProbabilityMeasure_map hO.aemeasurable
  exact measurable_regionalProductAverage (ν := μ.map O) _
    (measurable_regionalQuadraticCellObservable hm hB hα hρ strength C q ψ S a)

set_option maxHeartbeats 2600000 in
theorem exists_regionalPhysicalInitialQuadraticCellAverage_error_and_moments {m δ α c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε R : ℝ} [Fact (0 < (1 : ℝ)/(c*ε))] (hB : 0 ≤ B) (hε : 0 < ε),
      let ρ := c*ε
      let hρ := mul_pos hc hε
      ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ρ ≤ R/(32*Real.pi) →
      ∀ (strength C L : ℝ) (q : Fin 0 → ScreeningRadius) (z : UnitTorus),
      B*c^2 ≤ 1/8 → |C| * ρ^2 ≤ 1/8 →
      ∀ [Nonempty (Metric.closedBall z R)] (A : Set UnitTorus) (hA : MeasurableSet A),
      Metric.closedBall z (R+ε*φ.radius) ⊆ A →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus), MeasurableSet S →
      S ⊆ Metric.closedBall z (ρ/2) →
      ∀ {w a : ℝ}, 0 ≤ w → 0 < a → (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      let μ := physicalScreeningProductLaw P L q
      let I := screeningRegionalInput φ W hε (Metric.closedBall z R) A hA emptyCentreRead
      let G := regionalPhysicalInitialQuadraticCellAverage φ W hm hB hε hα hρ strength C L q
        (Metric.closedBall z R) A hA ψ S a ∘ I
      let U := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let F (p : Ω × EmptyCandidates) := physicalKernelSourceCellPairing
        (physicalQuadraticCorrectionKernel hm hρ ht U) ψ S p.1/a
      Integrable F μ →
      (∫ p, G p ∂μ) = (∫ p, F p ∂μ) ∧
      (∀ᵐ p ∂μ, |F p-G p| ≤ w*B₀*ρ^2*Real.exp (-(γ*(R/ρ)))/a) ∧
      ∀ k : ℕ, Integrable (fun p ↦ |F p|^k) μ →
        Integrable (fun p ↦ |G p|^k) μ ∧ (∫ p, |G p|^k ∂μ) ≤ ∫ p, |F p|^k ∂μ := by
  obtain ⟨B₀,γ,hB₀,hγ,hLocal⟩ := exists_physicalQuadraticSourceCell_locality hm
    (show 0 < 3*δ by positivity) hα (show (0:ℝ) ≤ 1/2 by norm_num)
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro φ W B ε R _ hB hε ρ hρ h₁ hπ hTime hRadius strength C L q z hSize hTerm
    _ A hA hGauss ψ S hS hSball w a hw ha hψ μ I G U ht F hInt
  let E := Metric.closedBall z R
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (emptyCentreRead i)ᶜ)
  have hI : Measurable I := measurable_screeningRegionalInput φ W hε E A hA emptyCentreRead emptyCentreRead_measurable
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ i.elim0)
  let μ₀ := μ.map I
  let μ₁ := μ.map O
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map hO.aemeasurable
  let J := fun p ↦ (I p,O p)
  have hJ : Measurable J := hI.prodMk hO
  have hInd : IndepFun I O μ := indepFun_screeningRegionalInput_compl φ W hε E A hA L q emptyCentreRead emptyCentreRead_measurable
  have hLaw : μ.map J = μ₀.prod μ₁ :=
    (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hO.aemeasurable).mp hInd
  let U' := physicalRegionalScreeningReconstruction m hm hB strength ε C q emptyCentreRead emptyCentreRead_measurable
  let F' := regionalQuadraticCellObservable (ε := ε) hm hB hα hρ strength C q ψ S a
  have hF' : Measurable F' := measurable_regionalQuadraticCellObservable hm hB hα hρ strength C q ψ S a
  have hEq : F =ᵐ[μ] fun p ↦ F' (I p,O p) := by
    filter_upwards [physicalScreening_operator_eq_reconstruction
      φ W m hm hB hε strength C L q E A hA emptyCentreRead emptyCentreRead_measurable] with p hp
    rw [physicalScreeningOnProduct_empty_operator] at hp
    change U.operator p.1 = U'.operator (I p,O p) at hp
    simp only [F,F',regionalQuadraticCellObservable,U',physicalKernelSourceCellPairing,physicalQuadraticCorrectionKernel,hp]
  have hInt' : Integrable F' (μ₀.prod μ₁) := by
    rw [← hLaw,integrable_map_measure hF'.aestronglyMeasurable hJ.aemeasurable]
    exact hInt.congr hEq
  have hGap (p : Ω × EmptyCandidates) : physicalScreeningGapAt m hm hρ (3*δ)
      ((physicalScreeningOnProduct m hm U q).operator p) := by
    rw [physicalScreeningOnProduct_empty_operator,clampedScreeningInitial_operator_eq]
    exact physicalScreeningGapAt_of_initial_clamp hm hB hε hc hδsmall hSize hTerm (φ.sample W ε p.1)
  have hGap' : ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hρ (3*δ) (U'.operator p) :=
    physicalRegionalScreeningReconstruction_ae_gap φ W hm hρ hB hε strength C L q E A hA emptyCentreRead
      emptyCentreRead_measurable (ae_of_all _ hGap)
  have hReach : R+screeningScheduleInputReach q ≤ R := by simp [screeningScheduleInputReach]
  have hAgree : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, ∀ v ∈ Metric.closedBall z R,
      U'.value ((x,y'),v) = U'.value ((x,y),v) :=
    physicalRegionalScreeningReconstruction_eq_on_ball φ W m hm hB hε strength C L q z hReach
      A hA hGauss emptyCentreRead emptyCentreRead_measurable (fun i ↦ i.elim0)
  have hUbound : U'.bound = B/ε^2 + |C| := by
    unfold U' physicalRegionalScreeningReconstruction physicalScreeningOnProduct
    rw [List.ofFn_zero]
    rfl
  have hBound : ρ^2*(U'.bound+U'.bound) ≤ 1/2 := by
    rw [hUbound]
    have hId : ρ^2*(B/ε^2+|C|+(B/ε^2+|C|)) = 2*(B*c^2+|C| * ρ^2) := by
      dsimp only [ρ]
      field_simp [hε.ne'] <;> ring
    rw [hId]
    linarith only [hSize,hTerm]
  let d := w*B₀*ρ^2*Real.exp (-(γ*(R/ρ)))/a
  have hV : (volume : Measure UnitTorus).real S ≤ ρ^4 := by
    have h := unitTorus_measureReal_closedBall_le z (show 0 ≤ ρ/2 by positivity)
    exact (measureReal_mono hSball).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using h)
  have hOsc : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, |F' (x,y)-F' (x,y')| ≤ d := by
    filter_upwards [hAgree,Measure.ae_ae_of_ae_prod hGap'] with x hx hGapx
    filter_upwards [hx,hGapx] with y hy hGapy
    filter_upwards [hy,hGapx] with y' hy' hGapy'
    dsimp only [F',regionalQuadraticCellObservable,d]
    rw [← sub_div,abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right (hLocal hρ h₁ hπ hTime hRadius z S hS hSball hV
      U' U' (x,y) (x,y') hBound hGapy hGapy' (ae_of_all _ hy') ψ hw hψ) ha.le
  obtain ⟨_,hCond,hError⟩ := regionalProductAverage_pullback hI hO hInd hF' hEq hInt'
    (ae_abs_sub_regionalProductAverage_le F' hF' hInt' d hOsc)
  refine ⟨?_,hError,fun k hM ↦ regionalProductAverage_pullback_abs_pow_le hI hO hInd hF' hEq hInt hM⟩
  simpa only [preimage_univ,Measure.restrict_univ] using hCond univ MeasurableSet.univ

end FixedMass
