import FixedMass.PhysicalBinaryMassByArity
import FixedMass.PhysicalHeatCumulantMass
import FixedMass.PhysicalVarianceFlow

/-! Identification of the actual one- and two-slot spatial masses with
the constant Fourier observations of the screened operators. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalArityFullMass_two_eq_testedCovariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M) :
    let X (ω : Ω) := kernelPair (V ω) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    physicalArityFullMass P ht V 2 = physicalTestedCovariance P X X := by
  intro X
  obtain ⟨K,hK,hKB⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hI (p : Setoid (Fin 2)) (b : Quotient p) :
      Integrable (fun z : (UVDependentBlock p b → UnitTorus × UnitTorus) × Ω ↦
        ∏ i : UVDependentBlock p b, physicalHeatSmoothedKernel ht (V z.2) (z.1 i))
        ((Measure.pi (fun _ : UVDependentBlock p b ↦ (volume : Measure UnitTorus).prod volume)).prod P) := by
    let J := UVDependentBlock p b
    let D (z : (J → UnitTorus × UnitTorus) × Ω) :=
      ∏ i : J, physicalHeatSmoothedKernel ht (V z.2) (z.1 i)
    have hm (i : J) : Measurable (fun z : (J → UnitTorus × UnitTorus) × Ω ↦
        physicalHeatSmoothedKernel ht (V z.2) (z.1 i)) := by
      change Measurable ((fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V z.2) z.1) ∘
        (fun z : (J → UnitTorus × UnitTorus) × Ω ↦ (z.1 i,z.2)))
      exact (measurable_physicalHeatKernelField ht V hV).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
    have hD : Measurable D := Finset.measurable_prod Finset.univ fun i _ ↦ hm i
    refine (integrable_const ((K*M)^(Fintype.card J))).mono'
      hD.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    dsimp only [D]
    rw [norm_prod]
    refine (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun i _ ↦
      (hKB (V z.2) (z.1 i)).trans (mul_le_mul_of_nonneg_left (hB z.2) hK))).trans_eq ?_
    simp only [Finset.prod_const,Finset.card_univ]
    exact congrArg (fun n : ℕ ↦ (K*M)^n) (Fintype.card_congr (Equiv.refl _))
  unfold physicalArityFullMass
  rw [integral_physicalHeatCumulant_two_eq_constant P ht (fun _ : Fin 2 ↦ V) hI,uvOrderedCumulant_two]
  simp only [X,physicalTestedCovariance,kernelPair,torusOperatorFourierBasis_apply]

private def singleSlotEndpointOrder : Fin 1 × Bool ≃ Fin 2 where
  toFun p := if p.2 then 1 else 0
  invFun j := (0,if j = 0 then false else true)
  left_inv := by
    rintro ⟨i,b⟩
    fin_cases i <;> cases b <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

set_option maxHeartbeats 950000 in
theorem physicalArityFullMass_one_eq_testedMean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M) :
    physicalArityFullMass P ht V 1 =
      ∫ ω,kernelPair (V ω) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0) ∂P := by
  let T := UnitTorus
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 1 × Bool ↦ T) singleSlotEndpointOrder.symm
  let D := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ T)
  have hE := volume_measurePreserving_piCongrLeft (fun _ : Fin 1 × Bool ↦ T) singleSlotEndpointOrder.symm
  have hD : MeasurePreserving D (volume : Measure (Fin 2 → T)) ((volume : Measure T).prod volume) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure T))
  let A (x : Fin 1 × Bool → T) := physicalHeatCumulant P ht (fun _ : Fin 1 ↦ V) x
  have hA (z : T × T) : A (E (D.symm z)) =
      ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂P := by
    unfold A physicalHeatCumulant
    rw [uvOrderedCumulant_fin_one]
    congr 1
  obtain ⟨K,hK,hKB⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hI : Integrable (fun z : (T × T) × Ω ↦ physicalHeatSmoothedKernel ht (V z.2) z.1)
      (((volume : Measure T).prod volume).prod P) :=
    (integrable_const (K*M)).mono' (measurable_physicalHeatKernelField ht V hV).aestronglyMeasurable
      (.of_forall fun z ↦ (hKB _ _).trans (mul_le_mul_of_nonneg_left (hB z.2) hK))
  let e := D.symm.trans E
  have he : MeasurePreserving e ((volume : Measure T).prod volume) volume :=
    hE.comp (MeasurePreserving.symm D hD)
  have h := he.integral_comp' A
  change (∫ z : T × T,A (E (D.symm z)) ∂(volume : Measure T).prod volume) = _ at h
  change (∫ x,A x) = _
  rw [← h]
  calc
    _ = ∫ z : T × T, ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂P ∂(volume : Measure T).prod volume :=
      integral_congr_ae (.of_forall hA)
    _ = ∫ ω, ∫ z : T × T,physicalHeatSmoothedKernel ht (V ω) z ∂(volume : Measure T).prod volume ∂P :=
      integral_integral_swap hI
    _ = _ := integral_congr_ae (.of_forall fun ω ↦ by
      change (∫ z : UnitTorus × UnitTorus,physicalHeatSmoothedKernel ht (V ω) z
        ∂(volume : Measure UnitTorus).prod volume) =
        kernelPair (V ω) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
      rw [integral_physicalHeatSmoothedKernel_eq_constant]
      simp only [kernelPair,torusOperatorFourierBasis_apply])

end FixedMass

