import FixedMass.RegionalPhysicalKernelAverage
import FixedMass.PhysicalHeatKernelSpatialDecay
import FixedMass.PhysicalHeatKernelCellDecay

/-! Weighted amplitudes and independence of sums of the actual
regional kernel-cell averages. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

theorem exists_abs_regionalPhysicalKernelCellAverageOn_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {B ε r : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
        (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
        (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (z : UnitTorus) (S : Set UnitTorus),
      MeasurableSet S → S ⊆ Metric.closedBall z (r/2) → ∀ {b w : ℝ}, 0 ≤ b → 0 ≤ w →
      (∀ p : UnitTorus × UnitTorus, p.1 ∈ S → ‖ψ p‖ ≤ w) →
      let I := screeningRegionalInput φ W hε E A hA C
      let G := regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm L q
        E A hA C hC ψ S b ∘ I
      ∀ᵐ p ∂μ, |G p| ≤ w * B₀ * (2*b)^4 * r^2 := by
  obtain ⟨B₀,γ,hB₀,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  refine ⟨B₀,hB₀,?_⟩
  intro n φ W B ε r hB hε hr hr₁ hπr hTime strength counterterm L q E _ A hA C hC μ U hGap
    ψ z S hS hSub b w hb hw hWeight I G
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hI : Measurable I := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  let μ₀ := μ.map I
  let μ₁ := μ.map O
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map hO.aemeasurable
  let V := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
  let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let Aop := fun p ↦ effectivePotential K (V.operator p)
  let F := physicalKernelCellPairing ht Aop ψ S (b*r)
  have hGap' : ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hr δ (V.operator p) :=
    physicalRegionalScreeningReconstruction_ae_gap φ W hm hr hB hε strength counterterm L q E A hA C hC hGap
  have hb₀ : 0 ≤ b*r := mul_nonneg hb hr.le
  have hCellVol : (volume : Measure UnitTorus).real S ≤ r^4 := by
    refine (measureReal_mono hSub).trans ?_
    simpa only [show 2*(r/2) = r by ring] using
      unitTorus_measureReal_closedBall_le z (show 0 ≤ r/2 by positivity)
  have hSepVol := unitTorus_measureReal_closedBall_le (0 : UnitTorus) hb₀
  let d := w*B₀*(2*b)^4*r^2
  have hFAux : ∀ᵐ p ∂μ₀.prod μ₁, |F p| ≤ d := by
    filter_upwards [hGap'] with p hp
    have hK (xy : UnitTorus × UnitTorus) : ‖physicalHeatSmoothedKernel ht (Aop p) xy‖ ≤ B₀*r⁻¹^6 := by
      have h := hDecay hr hr₁ hπr hTime V p hp xy.1 xy.2
      exact h.trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
          (div_nonneg dist_nonneg hr.le))))
    refine (abs_physicalKernelCellPairing_le_of_kernel_bound ht Aop ψ hS hb₀ p hw hWeight
      (fun xy _ ↦ hK xy)).trans ?_
    calc
      _ ≤ w*(B₀*r⁻¹^6)*(r^4*(2*(b*r))^4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hCellVol hSepVol measureReal_nonneg (by positivity)) (by positivity)
      _ = d := by dsimp only [d]; field_simp [hr.ne']; ring
  have hAvg : ∀ᵐ x ∂μ₀, |regionalProductAverage μ₁ F x| ≤ d :=
    ae_abs_regionalProductAverage_le F hFAux
  have hMeas : Measurable (regionalProductAverage μ₁ F) :=
    measurable_regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm L q
      E A hA C hC ψ S b
  exact (ae_map_iff hI.aemeasurable (measurableSet_le hMeas.abs measurable_const)).mp hAvg

theorem exists_abs_regionalPhysicalKernelCellAverage_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {B ε r : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
        (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
        (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (z : UnitTorus) {b w : ℝ}, 0 ≤ b → 0 ≤ w →
      (∀ p : UnitTorus × UnitTorus, p.1 ∈ Metric.closedBall z (r/2) → ‖ψ p‖ ≤ w) →
      let I := screeningRegionalInput φ W hε E A hA C
      let G := regionalPhysicalKernelCellAverage φ W hm hB hε hα hr strength counterterm L q
        E A hA C hC ψ z b ∘ I
      ∀ᵐ p ∂μ, |G p| ≤ w * B₀ * (2*b)^4 * r^2 := by
  obtain ⟨B₀,hB₀,h⟩ := exists_abs_regionalPhysicalKernelCellAverageOn_le (P := P) hm hδ hα
  refine ⟨B₀,hB₀,?_⟩
  intro φ W B ε r hB hε hr hr₁ hπr hTime strength counterterm L q E _ A hA C hC μ U hGap
    ψ z b w hb hw hWeight
  exact h φ W hB hε hr hr₁ hπr hTime strength counterterm L q E A hA C hC hGap ψ z _
    Metric.isClosed_closedBall.measurableSet (fun _ hx ↦ hx) hb hw hWeight

theorem iIndepFun_grouped_regionalPhysicalKernelCellAveragesOn
    {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : ∀ j, I j → Set UnitTorus) [∀ j i, Nonempty (E j i)]
    (A : ∀ j, I j → Set UnitTorus) (hA : ∀ j i, MeasurableSet (A j i))
    (A' : J → Set UnitTorus) (hSubA : ∀ j i, A j i ⊆ A' j)
    (hDisA : Pairwise fun i j ↦ Disjoint (A' i) (A' j))
    (C : ∀ j, I j → Fin n → Set UnitTorus) (hC : ∀ j i k, MeasurableSet (C j i k))
    (C' : J → Fin n → Set UnitTorus) (hC' : ∀ j k, MeasurableSet (C' j k))
    (hSubC : ∀ j i k, C j i k ⊆ C' j k)
    (hDisC : Pairwise fun i j ↦ ∀ k, Disjoint (C' i k) (C' j k))
    (ψ : ∀ j, I j → C(UnitTorus × UnitTorus, ℝ)) (S : ∀ j, I j → Set UnitTorus)
    (b center : ∀ j, I j → ℝ) :
    iIndepFun (fun j p ↦ ∑ i, (regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm
      L q (E j i) (A j i) (hA j i) (C j i) (hC j i) (ψ j i) (S j i) (b j i)
        (screeningRegionalInput φ W hε (E j i) (A j i) (hA j i) (C j i) p) - center j i))
      (physicalScreeningProductLaw P L q) := by
  let F (j : J) (i : I j) := regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm
    L q (E j i) (A j i) (hA j i) (C j i) (hC j i) (ψ j i) (S j i) (b j i)
  have hF (j : J) (i : I j) : Measurable (F j i) :=
    measurable_regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm L q
      (E j i) (A j i) (hA j i) (C j i) (hC j i) (ψ j i) (S j i) (b j i)
  let G (j : J) (s : I j → ScreeningRegionalInput n) := ∑ i, (F j i (s i) - center j i)
  have hG (j : J) : Measurable (G j) :=
    Finset.measurable_sum _ fun i _ ↦ ((hF j i).comp (measurable_pi_apply i)).sub_const _
  exact (iIndepFun_screeningRegionalInput_grouped φ W hε E A hA A' hSubA hDisA
    L q C hC C' hC' hSubC hDisC).comp G hG

theorem iIndepFun_grouped_regionalPhysicalKernelCellAverages
    {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : ∀ j, I j → Set UnitTorus) [∀ j i, Nonempty (E j i)]
    (A : ∀ j, I j → Set UnitTorus) (hA : ∀ j i, MeasurableSet (A j i))
    (A' : J → Set UnitTorus) (hSubA : ∀ j i, A j i ⊆ A' j)
    (hDisA : Pairwise fun i j ↦ Disjoint (A' i) (A' j))
    (C : ∀ j, I j → Fin n → Set UnitTorus) (hC : ∀ j i k, MeasurableSet (C j i k))
    (C' : J → Fin n → Set UnitTorus) (hC' : ∀ j k, MeasurableSet (C' j k))
    (hSubC : ∀ j i k, C j i k ⊆ C' j k)
    (hDisC : Pairwise fun i j ↦ ∀ k, Disjoint (C' i k) (C' j k))
    (ψ : ∀ j, I j → C(UnitTorus × UnitTorus, ℝ)) (z : ∀ j, I j → UnitTorus)
    (b center : ∀ j, I j → ℝ) :
    iIndepFun (fun j p ↦ ∑ i, (regionalPhysicalKernelCellAverage φ W hm hB hε hα hr strength counterterm
      L q (E j i) (A j i) (hA j i) (C j i) (hC j i) (ψ j i) (z j i) (b j i)
        (screeningRegionalInput φ W hε (E j i) (A j i) (hA j i) (C j i) p) - center j i))
      (physicalScreeningProductLaw P L q) :=
  iIndepFun_grouped_regionalPhysicalKernelCellAveragesOn φ W hm hB hε hα hr strength counterterm L q
    E A hA A' hSubA hDisA C hC C' hC' hSubC hDisC ψ (fun j i ↦ Metric.closedBall (z j i) (r/2)) b center

theorem exists_regionalPhysicalKernelCellAverageOn_full_error {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r R M b : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ b → r / 2 + b*r ≤ R / (32 * Real.pi) →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
        (z : UnitTorus), R + screeningScheduleInputReach q ≤ M →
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
      let F := physicalFullKernelCellPairing (mul_pos hα (sq_pos_of_pos hr))
        (fun p ↦ effectivePotential K (U.operator p)) ψ S
      ∀ᵐ p ∂μ, |F p - G p| ≤ w * B₀ * r^2 *
        (Real.exp (-γ*b) + (2*b)^4 * Real.exp (-γ*(R/r))) := by
  obtain ⟨A,γ₁,hA,hγ₁,hTail⟩ := exists_physicalFullKernelCellPairing_sub_truncated_le_of_subset hm hδ hα
  obtain ⟨B,γ₂,hB,hγ₂,hLocal⟩ :=
    exists_regionalPhysicalKernelCellAverage_error_of_weight_of_subset (P := P) hm hδ hα
  let C₀ := max A B
  let γ := min γ₁ γ₂
  have hC₀ : 0 ≤ C₀ := hA.trans (le_max_left _ _)
  refine ⟨C₀,γ,hC₀,lt_min hγ₁ hγ₂,?_⟩
  intro n φ W B' ε r R M b hB' hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q z hReach
    _ ARegion hARegion hGauss C hC hCandidates μ U hGap ψ S hS hSub w hw hWeight I G K F
  let F₀ := physicalKernelCellPairing (mul_pos hα (sq_pos_of_pos hr))
    (fun p ↦ effectivePotential K (U.operator p)) ψ S (b*r)
  have h₁ : ∀ᵐ p ∂μ, |F p - F₀ p| ≤ w*A*r^2*Real.exp (-γ₁*b) :=
    hGap.mono fun p hp ↦ hTail hr hr₁ hπr hTime U p hp ψ z b S hS hSub hw hWeight
  have h₂ : ∀ᵐ p ∂μ, |F₀ p - G p| ≤ w*B*(2*b)^4*r^2*Real.exp (-γ₂*(R/r)) :=
    (hLocal φ W hB' hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q z hReach
      ARegion hARegion hGauss C hC hCandidates hGap ψ S hS hSub w hw hWeight).2
  have hR : 0 < R := (div_pos_iff_of_pos_right (by positivity : 0 < 32*Real.pi)).mp (hr.trans_le hRadius)
  have hE₁ : Real.exp (-γ₁*b) ≤ Real.exp (-γ*b) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hb)
  have hE₂ : Real.exp (-γ₂*(R/r)) ≤ Real.exp (-γ*(R/r)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (div_nonneg hR.le hr.le))
  filter_upwards [h₁,h₂] with p h₁p h₂p
  rw [← sub_add_sub_cancel (F p) (F₀ p) (G p)]
  refine ((abs_add_le _ _).trans (add_le_add h₁p h₂p)).trans ?_
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left A B) hw) (sq_nonneg r)) hE₁
      (Real.exp_pos _).le (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right A B) hw) (by positivity : 0 ≤ (2*b)^4)) (sq_nonneg r)) hE₂
      (Real.exp_pos _).le (by positivity))).trans_eq ?_
  ring

theorem exists_regionalPhysicalKernelCellAverage_full_error {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r R M b : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ b → r / 2 + b*r ≤ R / (32 * Real.pi) →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
        (z : UnitTorus), R + screeningScheduleInputReach q ≤ M →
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
      let F := physicalFullKernelCellPairing (mul_pos hα (sq_pos_of_pos hr))
        (fun p ↦ effectivePotential K (U.operator p)) ψ (Metric.closedBall z (r/2))
      ∀ᵐ p ∂μ, |F p - G p| ≤ w * B₀ * r^2 *
        (Real.exp (-γ*b) + (2*b)^4 * Real.exp (-γ*(R/r))) := by
  obtain ⟨B₀,γ,hB₀,hγ,h⟩ := exists_regionalPhysicalKernelCellAverageOn_full_error (P := P) hm hδ hα
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro φ W B ε r R M b hB hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q z hReach
    _ A hA hGauss C hC hCandidates μ U hGap ψ w hw hWeight
  exact h φ W hB hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q z hReach
    A hA hGauss C hC hCandidates hGap ψ _ Metric.isClosed_closedBall.measurableSet (fun _ hx ↦ hx) w hw hWeight

end FixedMass
