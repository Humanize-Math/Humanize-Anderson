import FixedMass.PhysicalCoupledResidualCountBound
import FixedMass.PhysicalCandidateScheduleMoments
import FixedMass.PoissonContourScoreTail

/-! The coarse physical score is square-integrable under the actual
paired Gaussian and raw Poisson schedule law. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap ENNReal FixedMass NNReal

namespace FixedMass
noncomputable section

private theorem memLp_scheduleCount {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (r : Fin n → ℝ≥0) :
    MemLp (fun w : Fin n → CandidateConfiguration X ↦ ∑ i, ((w i).1 : ℝ)) 2
      (Measure.pi fun i ↦ poissonCandidates μ (r i)) := by
  have hM : Measurable (fun w : Fin n → CandidateConfiguration X ↦ ∑ i, ((w i).1 : ℝ)) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_candidateConfiguration_count_real.comp (measurable_pi_apply i)
  exact (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
    (integral_sq_schedule_poissonCandidates_count_le μ r).1

private theorem measurePreserving_first_of_product
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure Q] :
    MeasurePreserving (Prod.fst : X × Y → X) (P.prod Q) P :=
  ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩

private theorem measurePreserving_second_of_product
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [SFinite Q] :
    MeasurePreserving (Prod.snd : X × Y → Y) (P.prod Q) Q :=
  ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩

theorem memLp_physicalRawScheduleTotal
    {n : ℕ} (P₀ : Measure (C(UnitTorus, ℂ) × C(UnitTorus, ℂ))) [IsProbabilityMeasure P₀]
    (v : ℝ≥0) (rate : Fin n → ℝ≥0) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
    MemLp (physicalRawScheduleTotal (n := n)) 2 μ := by
  intro M₀ M₁ μ
  let R₀ (i : Fin n) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  have hW₀ : MemLp (fun p : PhysicalResidualScheduleInput n ↦ ∑ i, ((p.2.1 i).1 : ℝ)) 2 μ :=
    (memLp_scheduleCount unitTorusDoubleMarkedCentreLaw rate).comp_measurePreserving
      ((measurePreserving_first_of_product M₀ M₁).comp
        (measurePreserving_second_of_product (P₀.prod (gaussianReal 0 v)) (M₀.prod M₁)))
  have hW₁ : MemLp (fun p : PhysicalResidualScheduleInput n ↦ ∑ i, ((p.2.2 i).1 : ℝ)) 2 μ :=
    (memLp_scheduleCount unitTorusMarkedCentreLaw rate).comp_measurePreserving
      ((measurePreserving_second_of_product M₀ M₁).comp
        (measurePreserving_second_of_product (P₀.prod (gaussianReal 0 v)) (M₀.prod M₁)))
  unfold physicalRawScheduleTotal
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact (hW₀.const_mul (2 : ℝ)).add hW₁

theorem integral_physicalRawScheduleTotal
    {n : ℕ} (P₀ : Measure (C(UnitTorus, ℂ) × C(UnitTorus, ℂ))) [IsProbabilityMeasure P₀]
    (v : ℝ≥0) (rate : Fin n → ℝ≥0) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
    (∫ p, physicalRawScheduleTotal p ∂μ) = 3*∑ i, (rate i : ℝ) := by
  intro M₀ M₁ μ
  let R₀ (i : Fin n) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  let W₀ (p : Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) := ∑ i, ((p i).1 : ℝ)
  let W₁ (p : Fin n → UnitTorusCandidate) := ∑ i, ((p i).1 : ℝ)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)))
  have h₀ := (measurePreserving_first_of_product M₀ M₁).comp
        (measurePreserving_second_of_product (P₀.prod (gaussianReal 0 v)) (M₀.prod M₁))
  have h₁ := (measurePreserving_second_of_product M₀ M₁).comp
        (measurePreserving_second_of_product (P₀.prod (gaussianReal 0 v)) (M₀.prod M₁))
  have hL₀ : MemLp W₀ 2 M₀ := memLp_scheduleCount unitTorusDoubleMarkedCentreLaw rate
  have hL₁ : MemLp W₁ 2 M₁ := memLp_scheduleCount unitTorusMarkedCentreLaw rate
  have hI₀ := (hL₀.comp_measurePreserving h₀).integrable one_le_two
  have hI₁ := (hL₁.comp_measurePreserving h₁).integrable one_le_two
  have hEq₀ := integral_map h₀.measurable.aemeasurable (h₀.map_eq.symm ▸ hL₀.aestronglyMeasurable)
  have hEq₁ := integral_map h₁.measurable.aemeasurable (h₁.map_eq.symm ▸ hL₁.aestronglyMeasurable)
  rw [h₀.map_eq] at hEq₀
  rw [h₁.map_eq] at hEq₁
  have hPoint (p : PhysicalResidualScheduleInput n) :
      physicalRawScheduleTotal p = 2*W₀ p.2.1+W₁ p.2.2 := by
    unfold physicalRawScheduleTotal W₀ W₁
    rw [Finset.sum_add_distrib,Finset.mul_sum]
  simp_rw [hPoint]
  change (∫ p, 2 * (W₀ ∘ Prod.fst ∘ Prod.snd) p + (W₁ ∘ Prod.snd ∘ Prod.snd) p
    ∂((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁))) = _
  rw [integral_add (hI₀.const_mul 2) hI₁,integral_const_mul]
  change 2 * (∫ p : PhysicalResidualScheduleInput n, W₀ p.2.1
    ∂((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁))) +
    (∫ p : PhysicalResidualScheduleInput n, W₁ p.2.2
    ∂((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁))) = _
  change (∫ p, W₀ p ∂M₀) = ∫ p : PhysicalResidualScheduleInput n, W₀ p.2.1
    ∂((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)) at hEq₀
  change (∫ p, W₁ p ∂M₁) = ∫ p : PhysicalResidualScheduleInput n, W₁ p.2.2
    ∂((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)) at hEq₁
  rw [← hEq₀,← hEq₁]
  rw [show (∫ w, W₀ w ∂M₀) = ∑ i, (rate i : ℝ) from integral_schedule_poissonCandidates_count_real _ _,
    show (∫ w, W₁ w ∂M₁) = ∑ i, (rate i : ℝ) from integral_schedule_poissonCandidates_count_real _ _]
  ring

theorem integral_sq_physicalRawScheduleTotal_le
    {n : ℕ} (P₀ : Measure (C(UnitTorus, ℂ) × C(UnitTorus, ℂ))) [IsProbabilityMeasure P₀]
    (v : ℝ≥0) (rate : Fin n → ℝ≥0) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
    (∫ p, physicalRawScheduleTotal p ^ 2 ∂μ) ≤
      9*((n : ℝ)*∑ i, ((rate i : ℝ)^2+rate i)) := by
  intro M₀ M₁ μ
  let R₀ (i : Fin n) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  let W₀ (p : Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) := ∑ i, ((p i).1 : ℝ)
  let W₁ (p : Fin n → UnitTorusCandidate) := ∑ i, ((p i).1 : ℝ)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)))
  have h₀ : MeasurePreserving (Prod.fst ∘ Prod.snd) μ M₀ :=
    (measurePreserving_first_of_product M₀ M₁).comp
      (measurePreserving_second_of_product (P₀.prod (gaussianReal 0 v)) (M₀.prod M₁))
  have h₁ : MeasurePreserving (Prod.snd ∘ Prod.snd) μ M₁ :=
    (measurePreserving_second_of_product M₀ M₁).comp
      (measurePreserving_second_of_product (P₀.prod (gaussianReal 0 v)) (M₀.prod M₁))
  have h₀' := integral_sq_schedule_poissonCandidates_count_le unitTorusDoubleMarkedCentreLaw rate
  have h₁' := integral_sq_schedule_poissonCandidates_count_le unitTorusMarkedCentreLaw rate
  have hI₀ : Integrable (fun p ↦ W₀ p^2) M₀ := h₀'.1
  have hI₁ : Integrable (fun p ↦ W₁ p^2) M₁ := h₁'.1
  have hJ₀ : Integrable (fun p : PhysicalResidualScheduleInput n ↦ W₀ p.2.1^2) μ :=
    (h₀.integrable_comp hI₀.aestronglyMeasurable).mpr hI₀
  have hJ₁ : Integrable (fun p : PhysicalResidualScheduleInput n ↦ W₁ p.2.2^2) μ :=
    (h₁.integrable_comp hI₁.aestronglyMeasurable).mpr hI₁
  have hEq₀ : (∫ p : PhysicalResidualScheduleInput n, W₀ p.2.1^2 ∂μ) = ∫ p, W₀ p^2 ∂M₀ := by
    rw [← h₀.map_eq]
    exact (integral_map h₀.measurable.aemeasurable (h₀.map_eq.symm ▸ hI₀.aestronglyMeasurable)).symm
  have hEq₁ : (∫ p : PhysicalResidualScheduleInput n, W₁ p.2.2^2 ∂μ) = ∫ p, W₁ p^2 ∂M₁ := by
    rw [← h₁.map_eq]
    exact (integral_map h₁.measurable.aemeasurable (h₁.map_eq.symm ▸ hI₁.aestronglyMeasurable)).symm
  have hI : Integrable (fun p ↦ physicalRawScheduleTotal p ^ 2) μ :=
    (memLp_two_iff_integrable_sq measurable_physicalRawScheduleTotal.aestronglyMeasurable).mp
      (memLp_physicalRawScheduleTotal P₀ v rate)
  have hPoint (p : PhysicalResidualScheduleInput n) :
      physicalRawScheduleTotal p ^ 2 ≤ 6*(W₀ p.2.1^2)+3*(W₁ p.2.2^2) := by
    have hW : physicalRawScheduleTotal p = 2*W₀ p.2.1+W₁ p.2.2 := by
      unfold physicalRawScheduleTotal W₀ W₁
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    rw [hW]
    nlinarith only [sq_nonneg (W₀ p.2.1-W₁ p.2.2)]
  have hBound := integral_mono hI ((hJ₀.const_mul 6).add (hJ₁.const_mul 3)) hPoint
  change _ ≤ ∫ p : PhysicalResidualScheduleInput n, 6*(W₀ p.2.1^2)+3*(W₁ p.2.2^2) ∂μ at hBound
  rw [integral_add (hJ₀.const_mul 6) (hJ₁.const_mul 3),integral_const_mul,integral_const_mul,hEq₀,hEq₁] at hBound
  have h₀B : (∫ p, W₀ p^2 ∂M₀) ≤ (n : ℝ)*∑ i, ((rate i : ℝ)^2+rate i) := by
    simpa only [Fintype.card_fin,W₀] using h₀'.2
  have h₁B : (∫ p, W₁ p^2 ∂M₁) ≤ (n : ℝ)*∑ i, ((rate i : ℝ)^2+rate i) := by
    simpa only [Fintype.card_fin,W₁] using h₁'.2
  linarith only [hBound,h₀B,h₁B]

set_option maxHeartbeats 1300000 in
theorem memLp_physicalResidualGeometricScore
    {n : ℕ} (P₀ : Measure (C(UnitTorus, ℂ) × C(UnitTorus, ℂ))) [IsProbabilityMeasure P₀]
    (v : ℝ≥0) (rate : Fin n → ℝ≥0) {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin n → ScreeningRadius)
    {r : ℝ} (hr : 0 < r) (hq : ∀ i, (q i).radius ≤ r)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) (E : Set UnitTorus) (hE : MeasurableSet E) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
    MemLp (physicalResidualGeometricScore hB strength ε counterterm m hm q r (v : ℝ) c₀ c₁ d A S E) 2 μ := by
  intro M₀ M₁ μ
  let R₀ (i : Fin n) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)))
  let X (p : PhysicalResidualScheduleInput n) := p.1.2
  have hX : MemLp X 2 μ := by
    have hX' : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (integral_sq_centeredGaussian_le v).1
    exact hX'.comp_measurePreserving
      ((measurePreserving_second_of_product P₀ (gaussianReal 0 v)).comp
        (measurePreserving_first_of_product (P₀.prod (gaussianReal 0 v)) (M₀.prod M₁)))
  have hW : MemLp (physicalRawScheduleTotal (n := n)) 2 μ := memLp_physicalRawScheduleTotal P₀ v rate
  have hRel : MemLp (fun p : PhysicalResidualScheduleInput n ↦
      |p.1.2| / (v : ℝ)+c₀+c₁*physicalRawScheduleTotal p) 2 μ := by
    have hAbs : MemLp (fun p : PhysicalResidualScheduleInput n ↦ |p.1.2|) 2 μ := by
      simpa only [X,Real.norm_eq_abs] using hX.norm
    simpa only [div_eq_mul_inv,mul_comm (v : ℝ)⁻¹] using
      ((hAbs.const_mul (v : ℝ)⁻¹).add (memLp_const c₀)).add (hW.const_mul c₁)
  let C := physicalResidualGeometricScore hB strength ε counterterm m hm q r (v : ℝ) c₀ c₁ d A S E
  have hC : Measurable C := measurable_physicalResidualGeometricScore hB strength ε counterterm m hm q r
    (v : ℝ) c₀ c₁ d A S hA hS E hE
  have hC₀ (p : PhysicalResidualScheduleInput n) : 0 ≤ C p := by
    let U := clampedScreeningInitial hB strength ε counterterm
      (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    have hL := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualOriginalSample d p)).1
    have hR := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualReplacementSample d A S p)).1
    exact add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) v.coe_nonneg) hc₀) (mul_nonneg hc₁ (add_nonneg hL hR))
  apply hRel.mono hC.aestronglyMeasurable
  exact ae_of_all _ fun p ↦ by
    have hLe := physicalResidualGeometricScore_le_raw hB strength ε counterterm m hm q hr hq (v : ℝ) c₀
      hc₁ d A S E p
    change ‖C p‖ ≤ ‖|p.1.2| / (v : ℝ)+c₀+c₁*physicalRawScheduleTotal p‖
    rw [Real.norm_of_nonneg (hC₀ p),Real.norm_of_nonneg ((hC₀ p).trans hLe)]
    exact hLe

set_option maxHeartbeats 1600000 in
theorem integral_sq_physicalResidualGeometricScore_le
    {n : ℕ} (P₀ : Measure (C(UnitTorus, ℂ) × C(UnitTorus, ℂ))) [IsProbabilityMeasure P₀]
    (v : ℝ≥0) (rate : Fin n → ℝ≥0) {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin n → ScreeningRadius)
    {r : ℝ} (hr : 0 < r) (hq : ∀ i, (q i).radius ≤ r)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) (E : Set UnitTorus) (hE : MeasurableSet E) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
    (∫ p, physicalResidualGeometricScore hB strength ε counterterm m hm q r (v : ℝ) c₀ c₁ d A S E p ^ 2 ∂μ) ≤
      3 * ((8 * Real.exp ((v : ℝ)/2)) / (v : ℝ)^2 + c₀^2 + c₁^2 * (9*((n : ℝ)*∑ i, ((rate i : ℝ)^2+rate i)))) := by
  intro M₀ M₁ μ
  let R₀ (i : Fin n) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)))
  let C := physicalResidualGeometricScore hB strength ε counterterm m hm q r (v : ℝ) c₀ c₁ d A S E
  let X (p : PhysicalResidualScheduleInput n) := p.1.2
  let N := physicalRawScheduleTotal (n := n)
  have hX : MeasurePreserving X μ (gaussianReal 0 v) :=
    (measurePreserving_second_of_product P₀ (gaussianReal 0 v)).comp
      (measurePreserving_first_of_product (P₀.prod (gaussianReal 0 v)) (M₀.prod M₁))
  have hXI := (integral_sq_centeredGaussian_le v).1
  have hXI' : Integrable (fun p ↦ X p^2) μ := (hX.integrable_comp hXI.aestronglyMeasurable).mpr hXI
  have hNI : Integrable (fun p ↦ N p^2) μ :=
    (memLp_two_iff_integrable_sq measurable_physicalRawScheduleTotal.aestronglyMeasurable).mp
      (memLp_physicalRawScheduleTotal P₀ v rate)
  have hCI : Integrable (fun p ↦ C p^2) μ :=
    (memLp_two_iff_integrable_sq (measurable_physicalResidualGeometricScore hB strength ε counterterm m hm
      q r (v : ℝ) c₀ c₁ d A S hA hS E hE).aestronglyMeasurable).mp
      (memLp_physicalResidualGeometricScore P₀ v rate hB strength ε counterterm m hm q hr hq hc₀ hc₁ d A S hA hS E hE)
  have hC₀ (p : PhysicalResidualScheduleInput n) : 0 ≤ C p := by
    let U := clampedScreeningInitial hB strength ε counterterm
      (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    have hL := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualOriginalSample d p)).1
    have hR := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualReplacementSample d A S p)).1
    exact add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) v.coe_nonneg) hc₀) (mul_nonneg hc₁ (add_nonneg hL hR))
  have hP (p : PhysicalResidualScheduleInput n) :
      C p^2 ≤ 3*(X p^2/(v : ℝ)^2+c₀^2+c₁^2*N p^2) := by
    let w := |X p| / (v : ℝ)
    let s := c₁*N p
    have hC := physicalResidualGeometricScore_le_raw hB strength ε counterterm m hm q hr hq (v : ℝ) c₀
      hc₁ d A S E p
    have hS := pow_le_pow_left₀ (hC₀ p) hC 2
    change C p^2 ≤ (w+c₀+s)^2 at hS
    refine hS.trans ?_
    have hw : w^2 = X p^2/(v : ℝ)^2 := by rw [show w = |X p|/(v : ℝ) from rfl,div_pow,sq_abs]
    have hs : s^2 = c₁^2*N p^2 := mul_pow _ _ _
    rw [← hw,← hs]
    nlinarith only [sq_nonneg (w-c₀),sq_nonneg (w-s),sq_nonneg (c₀-s)]
  have hXD := hXI'.div_const ((v : ℝ)^2)
  have hNN := hNI.const_mul (c₁^2)
  have hUpper := integral_mono hCI (((hXD.add (integrable_const (c₀^2))).add hNN).const_mul 3) hP
  change _ ≤ ∫ p, 3*(X p^2/(v : ℝ)^2+c₀^2+c₁^2*N p^2) ∂μ at hUpper
  have hAdd₀ := integral_add hXD (integrable_const (c₀^2))
  have hAdd₁ := integral_add (hXD.add (integrable_const (c₀^2))) hNN
  simp only [Pi.add_apply] at hAdd₀ hAdd₁
  have hMass : μ.real univ = 1 := by simp [Measure.real_def]
  rw [integral_const_mul,hAdd₁,hAdd₀,integral_div,integral_const,hMass,one_smul,integral_const_mul] at hUpper
  have hEq : (∫ p, X p^2 ∂μ) = ∫ t : ℝ, t^2 ∂gaussianReal 0 v := by
    rw [← hX.map_eq]
    exact (integral_map hX.measurable.aemeasurable (hX.map_eq.symm ▸ hXI.aestronglyMeasurable)).symm
  rw [hEq] at hUpper
  have hNBound := integral_sq_physicalRawScheduleTotal_le P₀ v rate
  have hXBound := (integral_sq_centeredGaussian_le v).2
  exact hUpper.trans (by gcongr)

end
end FixedMass
