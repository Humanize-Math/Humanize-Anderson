import FixedMass.PhysicalGeneratorRelativeSmoothing

/-! Uniform pointwise bounds for the fixed-output cumulants and their
generation sources on a bounded screened path. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_physicalHeatCumulant_uniform_bound (I : Type*) [Fintype I] {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (V : I → Ω → UnitTorusOperator),
      (∀ i f, Measurable (fun ω ↦ V i ω f)) → (∀ i ω, ‖V i ω‖ ≤ M) →
      ∀ x, ‖physicalHeatCumulant P ht V x‖ ≤ C := by
  obtain ⟨K,hK,hKB⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  let B := K*M
  have hB : 0 ≤ B := mul_nonneg hK hM
  refine ⟨|cumulantWeightSum I*B^(Fintype.card I)|,abs_nonneg _,?_⟩
  intro Ω _ P _ V hV hVB x
  let X (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V i ω) (x (i,false),x (i,true))
  have hXm (i : I) : Measurable (X i) := by
    change Measurable ((fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      ∘ (fun ω : Ω ↦ ((x (i,false),x (i,true)),ω)))
    exact (measurable_physicalHeatKernelField ht (V i) (hV i)).comp (measurable_const.prodMk measurable_id)
  have hXb (i : I) (ω : Ω) : ‖X i ω‖ ≤ B :=
    (hKB _ _).trans (mul_le_mul_of_nonneg_left (hVB i ω) hK)
  have h := norm_uvOrderedCumulant_le_of_slotLpBounds (P := P) X hXm
    (fun _ ↦ B) (fun _ ↦ hB) fun i ↦ by
      simpa only [measure_univ,ENNReal.one_rpow,one_mul] using
        (eLpNorm_le_of_ae_bound (μ := P) (p := (Fintype.card I : ℝ≥0∞)) (.of_forall (hXb i)))
  exact (by simpa only [Finset.prod_const,Finset.card_univ] using h : ‖uvOrderedCumulant P X‖ ≤ _).trans
    (le_abs_self _)

theorem exists_physicalGenerator_uniform_bound (I : Type*) [Fintype I] {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (V : Ω → UnitTorusOperator) (H : UnitTorusOperator),
      ‖H‖ ≤ M → (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      ∀ x : I × Bool → UnitTorus, ‖∑ i : I, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x‖ ≤ C := by
  obtain ⟨B,hB,h⟩ := exists_physicalHeatCumulant_uniform_bound I ht
    (show 0 ≤ M+M*M*M by positivity)
  refine ⟨(Fintype.card I : ℝ)*B,mul_nonneg (Nat.cast_nonneg _) hB,?_⟩
  intro Ω _ P _ V H hH hV hVB x
  have hI (i : I) : ‖physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x‖ ≤ B := by
    apply h P (ordinaryGeneratorSlots V H i) (fun j f ↦ measurable_ordinaryGeneratorSlots_apply V hV H i j f)
    intro j ω
    exact (ordinaryGeneratorSlots_norm_le hM V H hVB i j ω).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hM) hM) M)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hI i).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]))

end FixedMass

