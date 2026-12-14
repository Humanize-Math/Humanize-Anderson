import FixedMass.PhysicalHeatKernelUniformComparison
import FixedMass.PhysicalKernelCellAverage
import FixedMass.RegionalScreeningObservable

/-! Conditional cell averages on the actual Gaussian and marked
Poisson sample space. Outside resampling is applied to the literal
screened path, and the error has the physical cell volume factor. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

def regionalPhysicalKernelCellAverageOn (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (b : ℝ) :
    ScreeningRegionalInput n → ℝ :=
  let μ := physicalScreeningProductLaw P L q
  let μ₁ := μ.map (screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ))
  let V := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
  let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
  let F := physicalKernelCellPairing (mul_pos hα (sq_pos_of_pos hr))
    (fun p ↦ effectivePotential K (V.operator p)) ψ S (b*r)
  regionalProductAverage μ₁ F

def regionalPhysicalKernelCellAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (z : UnitTorus) (b : ℝ) :
    ScreeningRegionalInput n → ℝ :=
  regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm L q
    E A hA C hC ψ (Metric.closedBall z (r/2)) b

variable [IsProbabilityMeasure P]

theorem measurable_regionalPhysicalKernelCellAverageOn (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (b : ℝ) :
    Measurable (regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm L q
      E A hA C hC ψ S b) := by
  let V := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  let μ₁ := (physicalScreeningProductLaw P L q).map O
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map
    ((measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)).aemeasurable)
  exact measurable_regionalProductAverage (ν := μ₁) _ (measurable_physicalKernelCellPairing
    (mul_pos hα (sq_pos_of_pos hr)) _
    (fun f ↦ (V.measurable_effectiveAction m (r ^ 2) hm (pow_pos hr 2) f).fst) ψ _ _)

theorem measurable_regionalPhysicalKernelCellAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (z : UnitTorus) (b : ℝ) :
    Measurable (regionalPhysicalKernelCellAverage φ W hm hB hε hα hr strength counterterm L q
      E A hA C hC ψ z b) :=
  measurable_regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm L q
    E A hA C hC ψ (Metric.closedBall z (r/2)) b

theorem iIndepFun_regionalPhysicalKernelCellAverage {I : Type*}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : I → Set UnitTorus) [∀ i, Nonempty (E i)] (A : I → Set UnitTorus)
    (hA : ∀ i, MeasurableSet (A i)) (hDisA : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (C : I → Fin n → Set UnitTorus) (hC : ∀ i j, MeasurableSet (C i j))
    (hDisC : Pairwise fun i j ↦ ∀ k, Disjoint (C i k) (C j k))
    (ψ : I → C(UnitTorus × UnitTorus, ℝ)) (z : I → UnitTorus) (b : I → ℝ) :
    iIndepFun (fun i ↦ regionalPhysicalKernelCellAverage φ W hm hB hε hα hr strength counterterm L q
      (E i) (A i) (hA i) (C i) (hC i) (ψ i) (z i) (b i) ∘
      screeningRegionalInput φ W hε (E i) (A i) (hA i) (C i)) (physicalScreeningProductLaw P L q) :=
  (iIndepFun_screeningRegionalInput_family φ W hε E A hA hDisA L q C hC hDisC).comp _
    (fun i ↦ measurable_regionalPhysicalKernelCellAverage φ W hm hB hε hα hr strength counterterm L q
      (E i) (A i) (hA i) (C i) (hC i) (ψ i) (z i) (b i))

theorem exists_regionalPhysicalKernelCellAverage_error_of_weight_of_subset {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r R M b : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ b → r / 2 + b*r ≤ R / (32 * Real.pi) →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
        (z : UnitTorus) (hReach : R + screeningScheduleInputReach q ≤ M),
      ∀ [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A),
      Metric.closedBall z (M + ε*φ.radius) ⊆ A →
      ∀ (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)),
      (∀ i, Metric.closedBall z (R + screeningScheduleCentreReach q i) ⊆ C i) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus), MeasurableSet S →
      S ⊆ Metric.closedBall z (r/2) → ∀ (w : ℝ), 0 ≤ w →
      (∀ p : UnitTorus × UnitTorus, p.1 ∈ S → ‖ψ p‖ ≤ w) →
      let I := screeningRegionalInput φ W hε (Metric.closedBall z M) A hA C
      let G := regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm L q
        (Metric.closedBall z M) A hA C hC ψ S b ∘ I
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let F := physicalKernelCellPairing (mul_pos hα (sq_pos_of_pos hr))
        (fun p ↦ effectivePotential K (U.operator p)) ψ S (b*r)
      (∀ s : Set (ScreeningRegionalInput n), MeasurableSet s →
        (∫ p in I ⁻¹' s, G p ∂μ) = ∫ p in I ⁻¹' s, F p ∂μ) ∧
      ∀ᵐ p ∂μ, |F p - G p| ≤ w * B₀ * (2*b)^4 * r^2 * Real.exp (-γ*(R/r)) := by
  obtain ⟨B₀,γ,hB₀,hγ,hCompare⟩ := exists_physicalHeatSmoothedKernel_comparison_uniform hm hδ hα
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro n φ W B ε r R M b hB hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q z hReach
    _ A hA hGauss C hC hCandidates μ U hGap ψ S hS hSub w hw hWeight I G K F
  let E := Metric.closedBall z M
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hI : Measurable I := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  let μ₀ := μ.map I
  let μ₁ := μ.map O
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map hO.aemeasurable
  let V := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
  have ht := mul_pos hα (sq_pos_of_pos hr)
  have hτ := pow_pos hr 2
  let F' := physicalKernelCellPairing ht (fun p ↦ effectivePotential K (V.operator p)) ψ S (b*r)
  have hF' : Measurable F' := measurable_physicalKernelCellPairing ht _
    (fun f ↦ (V.measurable_effectiveAction m (r^2) hm hτ f).fst) ψ S (b*r)
  have hGap' : ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hr δ (V.operator p) :=
    physicalRegionalScreeningReconstruction_ae_gap φ W hm hr hB hε strength counterterm L q E A hA C hC hGap
  have hAgree : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, ∀ w ∈ Metric.closedBall z R,
      V.value ((x,y'),w) = V.value ((x,y),w) :=
    physicalRegionalScreeningReconstruction_eq_on_ball φ W m hm hB hε strength counterterm L q
      z hReach A hA hGauss C hC hCandidates
  let d := B₀ * r⁻¹^6 * Real.exp (-γ*(R/r))
  let M' := V.bound * r^2
  have hM' : 0 ≤ M' := mul_nonneg V.bound_nonneg (sq_nonneg r)
  have hSup : V.bound ≤ M'/r^2 := by dsimp only [M']; rw [mul_div_cancel_right₀ _ hτ.ne']
  let K' := (M' + M'^2/δ)/r^2
  have hEffBound : ∀ᵐ p ∂μ₀.prod μ₁, ‖effectivePotential K (V.operator p)‖ ≤ K' :=
    hGap'.mono fun p hp ↦ effectivePotential_norm_le_of_scaled_gap hm hr hδ hM' V p hSup hp
  have hOsc : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, ∀ w ∈ physicalKernelCellRegion S (b*r),
      ‖physicalHeatSmoothedKernel ht (effectivePotential K (V.operator (x,y))) w -
        physicalHeatSmoothedKernel ht (effectivePotential K (V.operator (x,y'))) w‖ ≤ d := by
    filter_upwards [hAgree,Measure.ae_ae_of_ae_prod hGap'] with x hx hGapx
    filter_upwards [hx,hGapx] with y hy hGapy
    filter_upwards [hy,hGapx] with y' hy' hGapy'
    intro w hw
    have h₀ := Metric.mem_closedBall.mp (hSub hw.1)
    have h₁ := Metric.mem_closedBall.mp hw.2
    have h2 : dist w.1 z ≤ R / (32 * Real.pi) :=
      h₀.trans ((le_add_of_nonneg_right (mul_nonneg hb hr.le)).trans hBoth)
    have h3 : dist w.2 z ≤ R / (32 * Real.pi) := by linarith [dist_triangle w.2 w.1 z]
    exact hCompare hr hr₁ hπr hTime hRadius z w.1 w.2 h2 h3 V V (x,y) (x,y') hGapy hGapy' (ae_of_all _ hy')
  have hK' : 0 ≤ K' := by dsimp only [K']; positivity
  have hb₀ : 0 ≤ b*r := mul_nonneg hb hr.le
  have hInt : Integrable F' (μ₀.prod μ₁) :=
    physicalEffectiveKernelCellPairing_integrable ht hm hτ V ψ hS hb₀ hK' hEffBound
  have hD := (physicalEffectiveKernelCellPairing_regional_average_of_weight ht hm hτ V ψ hS hb₀ hK' hw hWeight
    hEffBound hOsc).2.2
  have hEq : F =ᵐ[μ] fun p ↦ F' (I p,O p) := by
    filter_upwards [physicalScreening_operator_eq_reconstruction
      φ W m hm hB hε strength counterterm L q E A hA C hC] with p hp
    change U.operator p = V.operator (I p,O p) at hp
    change F p = F' (I p,O p)
    simp only [F,F',physicalKernelCellPairing,hp]
  obtain ⟨_,hCond,hError⟩ := regionalProductAverage_pullback hI hO
    (indepFun_screeningRegionalInput_compl φ W hε E A hA L q C hC) hF' hEq hInt hD
  refine ⟨hCond, hError.mono fun p hp ↦ hp.trans ?_⟩
  have hVolS : (volume : Measure UnitTorus).real S ≤ r ^ 4 := by
    have h := unitTorus_measureReal_closedBall_le z (show 0 ≤ r / 2 by positivity)
    exact (measureReal_mono hSub).trans (by simpa only [show 2 * (r / 2) = r by ring] using h)
  have hVolR := unitTorus_measureReal_closedBall_le (0 : UnitTorus) hb₀
  calc
    _ ≤ w * d * (r^4 * (2*(b*r))^4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hVolS hVolR measureReal_nonneg (by positivity)) (by positivity)
    _ = _ := by dsimp only [d]; field_simp [hr.ne'] <;> ring

theorem exists_regionalPhysicalKernelCellAverage_error_of_weight {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r R M b : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ b → r / 2 + b*r ≤ R / (32 * Real.pi) →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
        (z : UnitTorus) (hReach : R + screeningScheduleInputReach q ≤ M),
      ∀ [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A),
      Metric.closedBall z (M + ε*φ.radius) ⊆ A →
      ∀ (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)),
      (∀ i, Metric.closedBall z (R + screeningScheduleCentreReach q i) ⊆ C i) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (w : ℝ), 0 ≤ w →
      (∀ p : UnitTorus × UnitTorus, p.1 ∈ Metric.closedBall z (r/2) → ‖ψ p‖ ≤ w) →
      let I := screeningRegionalInput φ W hε (Metric.closedBall z M) A hA C
      let G := regionalPhysicalKernelCellAverage φ W hm hB hε hα hr strength counterterm L q
        (Metric.closedBall z M) A hA C hC ψ z b ∘ I
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let F := physicalKernelCellPairing (mul_pos hα (sq_pos_of_pos hr))
        (fun p ↦ effectivePotential K (U.operator p)) ψ (Metric.closedBall z (r/2)) (b*r)
      (∀ s : Set (ScreeningRegionalInput n), MeasurableSet s →
        (∫ p in I ⁻¹' s, G p ∂μ) = ∫ p in I ⁻¹' s, F p ∂μ) ∧
      ∀ᵐ p ∂μ, |F p - G p| ≤ w * B₀ * (2*b)^4 * r^2 * Real.exp (-γ*(R/r)) := by
  obtain ⟨B₀,γ,hB₀,hγ,h⟩ := exists_regionalPhysicalKernelCellAverage_error_of_weight_of_subset (P := P) hm hδ hα
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro φ W B ε r R M b hB hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q z hReach
    _ A hA hGauss C hC hCandidates μ U hGap ψ w hw hWeight
  exact h φ W hB hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q z hReach
    A hA hGauss C hC hCandidates hGap ψ _ Metric.isClosed_closedBall.measurableSet (fun _ hx ↦ hx) w hw hWeight

theorem exists_regionalPhysicalKernelCellAverage_error {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r R M b : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ b → r / 2 + b*r ≤ R / (32 * Real.pi) →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
        (z : UnitTorus) (hReach : R + screeningScheduleInputReach q ≤ M),
      ∀ [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A),
      Metric.closedBall z (M + ε*φ.radius) ⊆ A →
      ∀ (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)),
      (∀ i, Metric.closedBall z (R + screeningScheduleCentreReach q i) ⊆ C i) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ ψ : C(UnitTorus × UnitTorus, ℝ),
      let I := screeningRegionalInput φ W hε (Metric.closedBall z M) A hA C
      let G := regionalPhysicalKernelCellAverage φ W hm hB hε hα hr strength counterterm L q
        (Metric.closedBall z M) A hA C hC ψ z b ∘ I
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let F := physicalKernelCellPairing (mul_pos hα (sq_pos_of_pos hr))
        (fun p ↦ effectivePotential K (U.operator p)) ψ (Metric.closedBall z (r/2)) (b*r)
      (∀ s : Set (ScreeningRegionalInput n), MeasurableSet s →
        (∫ p in I ⁻¹' s, G p ∂μ) = ∫ p in I ⁻¹' s, F p ∂μ) ∧
      ∀ᵐ p ∂μ, |F p - G p| ≤ ‖ψ‖ * B₀ * (2*b)^4 * r^2 * Real.exp (-γ*(R/r)) := by
  obtain ⟨B₀,γ,hB₀,hγ,h⟩ := exists_regionalPhysicalKernelCellAverage_error_of_weight (P := P) (n := n) hm hδ hα
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro φ W B ε r R M b hB hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q z hReach
    _ A hA hGauss C hC hCandidates μ U hGap ψ
  exact h φ W hB hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q z hReach
    A hA hGauss C hC hCandidates hGap ψ ‖ψ‖ (norm_nonneg _) (fun p _ ↦ ψ.norm_coe_le_norm p)
end FixedMass
