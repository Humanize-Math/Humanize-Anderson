import FixedMass.PoissonConditionalComparison

/-! Simultaneous conditioning of two independent Poisson schedules on their
counts and centres, keeping an independent coordinate with the fresh marks. -/

open Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

local instance poissonPairConditioning_unitVolume : IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

private abbrev CentreArray {n : ℕ} (k : Fin n → ℕ) := ∀ i, Fin (k i) → UnitTorus
private abbrev MarkArray (U : Type*) {n : ℕ} (k : Fin n → ℕ) := ∀ i, Fin (k i) → U
private abbrev MarkedSchedule (U : Type*) (n : ℕ) :=
  Fin n → CandidateConfiguration (UnitTorus × U)

def centreArrayLaw {n : ℕ} (k : Fin n → ℕ) : Measure (CentreArray k) :=
  Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ (volume : Measure UnitTorus)

def markArrayLaw {U : Type*} [MeasurableSpace U] {n : ℕ}
    (ν : Measure U) (k : Fin n → ℕ) : Measure (MarkArray U k) :=
  Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ν

private instance {n : ℕ} (k : Fin n → ℕ) : IsFiniteMeasure (centreArrayLaw k) := by
  unfold centreArrayLaw
  infer_instance

private instance {U : Type*} [MeasurableSpace U] {n : ℕ}
    (ν : Measure U) [IsFiniteMeasure ν] (k : Fin n → ℕ) : IsFiniteMeasure (markArrayLaw ν k) := by
  unfold markArrayLaw
  infer_instance

private theorem poissonConditioning_prod_smul_left
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsFiniteMeasure Q] (a : ℝ≥0∞) :
    (a • P).prod Q = a • (P.prod Q) := by
  ext S hS
  rw [Measure.prod_apply hS, Measure.smul_apply, Measure.prod_apply hS,
    lintegral_smul_measure, smul_eq_mul]

def joinCountedSchedules {X Y U V : Type*} {n₀ n₁ : ℕ}
    (k₀ : Fin n₀ → ℕ) (k₁ : Fin n₁ → ℕ)
    (p : (X × (CentreArray k₀ × CentreArray k₁)) ×
      (Y × (MarkArray U k₀ × MarkArray V k₁))) :
    (X × Y) × (MarkedSchedule U n₀ × MarkedSchedule V n₁) :=
  ((p.1.1,p.2.1),(unitTorusPoissonScheduleAtCountsWithMarks k₀ p.1.2.1 p.2.2.1,
    unitTorusPoissonScheduleAtCountsWithMarks k₁ p.1.2.2 p.2.2.2))

private def countedScheduleLaw {U : Type*} [MeasurableSpace U] {n : ℕ}
    (ν : Measure U) (k : Fin n → ℕ) : Measure (MarkedSchedule U n) :=
  ((centreArrayLaw k).prod (markArrayLaw ν k)).map
    (fun p ↦ unitTorusPoissonScheduleAtCountsWithMarks k p.1 p.2)

private theorem measurePreserving_countedSchedule {U : Type*} [MeasurableSpace U] {n : ℕ}
    (ν : Measure U) (k : Fin n → ℕ) :
    MeasurePreserving (fun p ↦ unitTorusPoissonScheduleAtCountsWithMarks k p.1 p.2)
      ((centreArrayLaw k).prod (markArrayLaw ν k)) (countedScheduleLaw ν k) :=
  ⟨measurable_unitTorusPoissonScheduleAtCountsWithMarks k,rfl⟩

private theorem measurePreserving_joinCountedSchedules
    {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure X) (Q : Measure Y) (ν₀ : Measure U) (ν₁ : Measure V)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁]
    {n₀ n₁ : ℕ} (k₀ : Fin n₀ → ℕ) (k₁ : Fin n₁ → ℕ) :
    MeasurePreserving (joinCountedSchedules k₀ k₁)
      ((P.prod ((centreArrayLaw k₀).prod (centreArrayLaw k₁))).prod
        (Q.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))))
      ((P.prod Q).prod ((countedScheduleLaw ν₀ k₀).prod (countedScheduleLaw ν₁ k₁))) := by
  have h₁ := poissonConditioning_measurePreserving_swap_middle P Q
    ((centreArrayLaw k₀).prod (centreArrayLaw k₁)) ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))
  have h₂ := poissonConditioning_measurePreserving_product_maps (MeasurePreserving.id (P.prod Q))
    (poissonConditioning_measurePreserving_swap_middle
      (centreArrayLaw k₀) (markArrayLaw ν₀ k₀) (centreArrayLaw k₁) (markArrayLaw ν₁ k₁))
  have h₄ := poissonConditioning_measurePreserving_product_maps (MeasurePreserving.id (P.prod Q))
    (poissonConditioning_measurePreserving_product_maps
      (measurePreserving_countedSchedule ν₀ k₀) (measurePreserving_countedSchedule ν₁ k₁))
  exact h₄.comp (h₂.comp h₁)

private def scheduleCountWeight {n : ℕ} (r : Fin n → ℝ≥0) (k : Fin n → ℕ) : ℝ≥0∞ :=
  ∏ i, poissonPMF (r i) (k i)

private theorem scheduleCountWeight_ne_top {n : ℕ} (r : Fin n → ℝ≥0) (k : Fin n → ℕ) :
    scheduleCountWeight r k ≠ ⊤ := ENNReal.prod_ne_top fun i _ ↦ (poissonPMF (r i)).apply_ne_top (k i)

private theorem isFiniteMeasure_countWeight_smul {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    IsFiniteMeasure (a • P) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ha.lt_top (measure_lt_top _ _)

private theorem poissonPairConditioning_sum
    {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure X) (Q : Measure Y) (ν₀ : Measure U) (ν₁ : Measure V)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {n₀ n₁ : ℕ} (r₀ : Fin n₀ → ℝ≥0) (r₁ : Fin n₁ → ℝ≥0) :
    (P.prod Q).prod ((Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₀) (r₀ i)).prod
      (Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₁) (r₁ i))) =
    Measure.sum (fun k : (Fin n₀ → ℕ) × (Fin n₁ → ℕ) ↦
      (scheduleCountWeight r₀ k.1 * scheduleCountWeight r₁ k.2) •
        (((P.prod ((centreArrayLaw k.1).prod (centreArrayLaw k.2))).prod
          (Q.prod ((markArrayLaw ν₀ k.1).prod (markArrayLaw ν₁ k.2)))).map
          (joinCountedSchedules k.1 k.2))) := by
  let N₀ (k : Fin n₀ → ℕ) := scheduleCountWeight r₀ k • countedScheduleLaw ν₀ k
  let N₁ (k : Fin n₁ → ℕ) := scheduleCountWeight r₁ k • countedScheduleLaw ν₁ k
  letI : ∀ k : Fin n₀ → ℕ, IsFiniteMeasure (countedScheduleLaw ν₀ k) := fun k ↦ by
    unfold countedScheduleLaw
    infer_instance
  letI : ∀ k : Fin n₁ → ℕ, IsFiniteMeasure (countedScheduleLaw ν₁ k) := fun k ↦ by
    unfold countedScheduleLaw
    infer_instance
  letI : ∀ k : Fin n₀ → ℕ, IsFiniteMeasure (N₀ k) := fun k ↦
    isFiniteMeasure_countWeight_smul _ (scheduleCountWeight_ne_top r₀ k)
  letI : ∀ k : Fin n₁ → ℕ, IsFiniteMeasure (N₁ k) := fun k ↦
    isFiniteMeasure_countWeight_smul _ (scheduleCountWeight_ne_top r₁ k)
  have h₀ := measure_pi_unitTorusPoissonSchedule_conditioning_withMarks ν₀ r₀
  have h₁ := measure_pi_unitTorusPoissonSchedule_conditioning_withMarks ν₁ r₁
  change _ = Measure.sum N₀ at h₀
  change _ = Measure.sum N₁ at h₁
  rw [h₀,h₁,Measure.prod_sum,Measure.prod_sum_right]
  congr 1
  funext k
  have hW := ENNReal.mul_ne_top (scheduleCountWeight_ne_top r₀ k.1)
    (scheduleCountWeight_ne_top r₁ k.2)
  have hJ := measurePreserving_joinCountedSchedules P Q ν₀ ν₁ k.1 k.2
  change (P.prod Q).prod ((scheduleCountWeight r₀ k.1 • countedScheduleLaw ν₀ k.1).prod
    (scheduleCountWeight r₁ k.2 • countedScheduleLaw ν₁ k.2)) = _
  rw [poissonConditioning_prod_smul_right _ _ (scheduleCountWeight_ne_top r₁ k.2),
    poissonConditioning_prod_smul_left,smul_smul,mul_comm (scheduleCountWeight r₁ k.2),
    poissonConditioning_prod_smul_right _ _ hW,hJ.map_eq]

/-- A fixed-count, fixed-centre comparison between a complex phase and a
real envelope also holds after averaging the true marked Poisson experiment. -/
theorem norm_integral_le_of_two_poissonSchedules_fixed_centres
    {X Y U V E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure X) (Q : Measure Y) (ν₀ : Measure U) (ν₁ : Measure V)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {n₀ n₁ : ℕ} (r₀ : Fin n₀ → ℝ≥0) (r₁ : Fin n₁ → ℝ≥0)
    (F : (X × Y) × (MarkedSchedule U n₀ × MarkedSchedule V n₁) → E)
    (G : (X × Y) × (MarkedSchedule U n₀ × MarkedSchedule V n₁) → ℝ)
    (hF : Integrable F ((P.prod Q).prod
      ((Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₀) (r₀ i)).prod
        (Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₁) (r₁ i)))))
    (hG : Integrable G ((P.prod Q).prod
      ((Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₀) (r₀ i)).prod
        (Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₁) (r₁ i)))))
    (hC : ∀ (k₀ : Fin n₀ → ℕ) (k₁ : Fin n₁ → ℕ),
      (∏ i, poissonPMF (r₀ i) (k₀ i)) * (∏ i, poissonPMF (r₁ i) (k₁ i)) ≠ 0 →
      ∀ᵐ p ∂P.prod ((centreArrayLaw k₀).prod (centreArrayLaw k₁)),
        ‖∫ u, F (joinCountedSchedules k₀ k₁ (p,u))
          ∂Q.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))‖ ≤
        ∫ u, G (joinCountedSchedules k₀ k₁ (p,u)) ∂Q.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))) :
    ‖∫ p, F p ∂(P.prod Q).prod
      ((Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₀) (r₀ i)).prod
        (Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₁) (r₁ i)))‖ ≤
    ∫ p, G p ∂(P.prod Q).prod
      ((Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₀) (r₀ i)).prod
        (Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₁) (r₁ i))) := by
  let m₀ (k : (Fin n₀ → ℕ) × (Fin n₁ → ℕ)) :=
    P.prod ((centreArrayLaw k.1).prod (centreArrayLaw k.2))
  let m₁ (k : (Fin n₀ → ℕ) × (Fin n₁ → ℕ)) :=
    Q.prod ((markArrayLaw ν₀ k.1).prod (markArrayLaw ν₁ k.2))
  let a (k : (Fin n₀ → ℕ) × (Fin n₁ → ℕ)) := scheduleCountWeight r₀ k.1 * scheduleCountWeight r₁ k.2
  letI : ∀ k, IsFiniteMeasure (m₀ k) := fun _ ↦ inferInstanceAs (IsFiniteMeasure (Measure.prod _ _))
  letI : ∀ k, IsFiniteMeasure (m₁ k) := fun _ ↦ inferInstanceAs (IsFiniteMeasure (Measure.prod _ _))
  exact norm_integral_le_of_weighted_conditioning _ _ m₀ m₁ a
    (fun k ↦ ENNReal.mul_ne_top (scheduleCountWeight_ne_top r₀ k.1) (scheduleCountWeight_ne_top r₁ k.2))
    (fun k ↦ joinCountedSchedules k.1 k.2)
    (fun k ↦ (measurePreserving_joinCountedSchedules P Q ν₀ ν₁ k.1 k.2).measurable)
    _ (poissonPairConditioning_sum P Q ν₀ ν₁ r₀ r₁) F G hF hG (fun k ↦ hC k.1 k.2)

end
end FixedMass
