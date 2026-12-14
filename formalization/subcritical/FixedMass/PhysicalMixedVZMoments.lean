import FixedMass.PhysicalHeatCumulantMass
import FixedMass.ScreenedInverse

/-! Joint square integrability for the literal mixed covariance. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalMixedVZMoments_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open scoped Classical

private theorem measurePreserving_slot_eval {I T : Type*} [Fintype I] [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (i : I) :
    MeasurePreserving (fun z : I → T ↦ z i) (Measure.pi (fun _ : I ↦ ν)) ν := by
  refine ⟨measurable_pi_apply i, ?_⟩
  ext S hS
  let A (j : I) := if j = i then S else Set.univ
  have hPre : (fun z : I → T ↦ z i) ⁻¹' S = Set.pi Set.univ A := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j; simpa only [A, if_pos rfl] using h
      · simp [A, hj]
    · intro h
      simpa only [A, if_pos rfl] using h i
  rw [Measure.map_apply (measurable_pi_apply i) hS, hPre, Measure.pi_pi,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [A]
  · intro j _ hj
    simp [A, hj]

set_option maxHeartbeats 850000 in
/-- Joint L² integrability of each heat-smoothed slot is enough for all
block moments in the two-slot stochastic mass identity. -/
theorem physicalHeatCumulant_two_block_integrable_of_memLp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ} (ht : 0 < t)
    (V : Fin 2 → Ω → UnitTorusOperator)
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      2 (((volume : Measure UnitTorus).prod volume).prod P))
    (p : Setoid (Fin 2)) (b : Quotient p) :
    Integrable (fun z : (UVDependentBlock p b → UnitTorus × UnitTorus) × Ω ↦
      ∏ i : UVDependentBlock p b, physicalHeatSmoothedKernel ht (V i.1 z.2) (z.1 i))
      ((Measure.pi (fun _ : UVDependentBlock p b ↦ (volume : Measure UnitTorus).prod volume)).prod P) := by
  let I := UVDependentBlock p b
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let μ := (Measure.pi (fun _ : I ↦ ν)).prod P
  let Y (i : Fin 2) (z : (UnitTorus × UnitTorus) × Ω) := physicalHeatSmoothedKernel ht (V i z.2) z.1
  let eval (i : I) (z : (I → UnitTorus × UnitTorus) × Ω) := (z.1 i, z.2)
  let X (i : I) := Y i.1 ∘ eval i
  change ∀ i, MemLp (Y i) 2 (ν.prod P) at hLp
  letI : Nonempty I := ⟨⟨b.out, Quotient.out_eq b⟩⟩
  letI heatCumulantMass_unitVolumeProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((volume : Measure UnitTorus).prod volume))
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((Measure.pi (fun _ : I ↦ ν)).prod P))
  have hEval (i : I) : MeasurePreserving (eval i) μ (ν.prod P) :=
    (measurePreserving_slot_eval ν i).prod (MeasurePreserving.id P)
  have hL (i : I) : MemLp (X i) 2 μ := by
    change MemLp (Y i.1 ∘ eval i) 2 μ
    exact (hLp i.1).comp_measurePreserving (hEval i)
  exact integrable_fintype_prod_of_memLp X
    (show Fintype.card I ≤ 2 from Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hL

set_option maxHeartbeats 1000000 in
theorem physicalHeatCumulant_two_integrable_of_memLp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ} (ht : 0 < t)
    (V : Fin 2 → Ω → UnitTorusOperator)
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      2 (((volume : Measure UnitTorus).prod volume).prod P)) :
    Integrable (physicalHeatCumulant P ht V) := by
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let ν₂ := Measure.pi (fun _ : Fin 2 ↦ ν)
  let μ := ν₂.prod P
  let Y (i : Fin 2) (z : UnitTorus × UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (V i ω) z
  let Z (i : Fin 2) (z : (UnitTorus × UnitTorus) × Ω) := Y i z.1 z.2
  let eval (i : Fin 2) (z : (Fin 2 → UnitTorus × UnitTorus) × Ω) := (z.1 i, z.2)
  let X (i : Fin 2) := Z i ∘ eval i
  change ∀ i, MemLp (Z i) 2 (ν.prod P) at hLp
  let M (i : Fin 2) (z : UnitTorus × UnitTorus) := ∫ ω, Y i z ω ∂P
  let F (z : Fin 2 → UnitTorus × UnitTorus) := uvOrderedCumulant P (fun i ↦ Y i (z i))
  letI heatCumulantMass_unitVolumeProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((volume : Measure UnitTorus).prod volume))
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((Measure.pi (fun _ : Fin 2 ↦ ν)).prod P))
  have hEval (i : Fin 2) : MeasurePreserving (eval i) μ (ν.prod P) :=
    (measurePreserving_slot_eval ν i).prod (MeasurePreserving.id P)
  have hX (i : Fin 2) : MemLp (X i) 2 μ := by
    change MemLp (Z i ∘ eval i) 2 μ
    exact (hLp i).comp_measurePreserving (hEval i)
  have hProduct : Integrable (fun z ↦ X 0 z * X 1 z) μ := (hX 0).integrable_mul (hX 1)
  have hFirst : Integrable (fun z ↦ ∫ ω, Y 0 (z 0) ω * Y 1 (z 1) ω ∂P) ν₂ := hProduct.integral_prod_left
  have hM (i : Fin 2) : Integrable (M i) ν := ((hLp i).integrable (by norm_num)).integral_prod_left
  let D := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ UnitTorus × UnitTorus)
  let E := taggedCovarianceEndpointArrayEquiv4 (L := 1)
  have hD : MeasurePreserving D ν₂ (ν.prod ν) := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ν)
  have hE : MeasurePreserving E (ν.prod ν) volume := taggedCovarianceEndpointArrayEquiv4_measurePreserving
  have hED : MeasurePreserving (D.trans E) ν₂ volume := hE.comp hD
  have hMean : Integrable (fun z ↦ M 0 (z 0) * M 1 (z 1)) ν₂ :=
    (hD.integrable_comp_emb D.measurableEmbedding).mpr ((hM 0).mul_prod (hM 1))
  have hF : Integrable F ν₂ := (hFirst.sub hMean).congr (ae_of_all _ fun z ↦ by
    change (∫ ω, Y 0 (z 0) ω * Y 1 (z 1) ω ∂P) - M 0 (z 0) * M 1 (z 1) = F z
    exact (uvOrderedCumulant_two P (fun i ↦ Y i (z i))).symm)
  apply (hED.integrable_comp_emb (D.trans E).measurableEmbedding).mp
  refine hF.congr (ae_of_all _ fun z ↦ ?_)
  change F z = physicalHeatCumulant P ht V (E (D z))
  unfold physicalHeatCumulant F Y
  apply congrArg (uvOrderedCumulant P)
  funext i ω
  rw [show E (D z) (i, false) = (z i).1 from by fin_cases i <;> rfl,
    show E (D z) (i, true) = (z i).2 from by fin_cases i <;> rfl]

set_option maxHeartbeats 850000 in
theorem physicalMixedVZOperators_jointMemLp_of_effective_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t B ε : ℝ} (ht : 0 < t) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      ‖physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q 0 p‖ ≤ M) :
    let μ := physicalScreeningProductLaw P L q
    let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
    ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin n → UnitTorusCandidate)) ↦
      physicalHeatSmoothedKernel ht (V i z.2) z.1) 2 (((volume : Measure UnitTorus).prod volume).prod μ) := by
  intro μ V i
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let O := Ω × (Fin n → UnitTorusCandidate)
  let U := physicalScreeningOnProduct m hm
    (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
  let g := coupling strength ε
  let Z (z : (UnitTorus × UnitTorus) × O) := physicalHeatSmoothedKernel ht (V 1 z.2) z.1
  have hV (i : Fin 2) (f : UnitTorusL2) : Measurable (fun p ↦ V i p f) := by
    fin_cases i
    · exact measurable_fst.comp (U.measurable_effectiveAction m τ hm hτ f)
    · exact (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.measurable.comp
        (torusMultiplicationCLM.continuous.measurable.comp
          (measurable_const.smul ((φ.measurable_sample W ε).comp measurable_fst)))
  fin_cases i
  · obtain ⟨A, hA⟩ := (isCompact_range (continuous_physicalHeatVector (L := 1) ht).norm).bddAbove
    have hAN : 0 ≤ A := (norm_nonneg _).trans (hA (mem_range_self 0))
    have hState := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hBound
    refine MemLp.of_bound (measurable_physicalHeatKernelField ht (V 0) (hV 0)).aestronglyMeasurable
      (A * M * A) ?_
    filter_upwards [hState] with z hZ
    let a := physicalHeatVector ht z.1.1
    let b := physicalHeatVector ht z.1.2
    change ‖⟪a, V 0 z.2 b⟫_ℂ‖ ≤ A * M * A
    rw [mul_assoc]
    refine (norm_inner_le_norm (𝕜 := ℂ) a (V 0 z.2 b)).trans ?_
    exact mul_le_mul (hA (mem_range_self z.1.1)) (((V 0 z.2).le_opNorm b).trans
      (mul_le_mul hZ (hA (mem_range_self z.1.2)) (norm_nonneg _) hM)) (norm_nonneg _) hAN
  · change MemLp Z 2 (ν.prod μ)
    have hZ : Measurable Z := measurable_physicalHeatKernelField ht (V 1) (hV 1)
    obtain ⟨C, hC, hHeat⟩ := torusHeatKernel_bounded (L := 1) ht
    let candidates := Measure.pi (fun k ↦ poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L))
    letI : ∀ k : Fin n, IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L)) :=
      fun k ↦ poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q k).poissonRate L)
    letI : IsProbabilityMeasure candidates := inferInstanceAs (IsProbabilityMeasure (Measure.pi
      (fun k ↦ poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L))))
    have hJ (z : UnitTorus × UnitTorus) :
        Integrable (fun p : O ↦ ‖Z (z, p)‖ ^ 2) μ ∧ (∫ p, ‖Z (z, p)‖ ^ 2 ∂μ) ≤ g ^ 2 * C ^ 4 := by
      let f := unitHeatNoiseTest ht z.1 z.2
      let a : RealTorusL2 := ∫ x, f x • φ.test hε x
      have hF (x : UnitTorus) : ‖f x‖ ≤ C ^ 2 := by
        calc
          _ = ‖torusHeatKernel 1 t (z.1, x)‖ * ‖torusHeatKernel 1 t (z.2, x)‖ := by
            simp only [f, unitHeatNoiseTest, ContinuousMap.coe_mk, norm_mul, torusHeatKernel, Complex.norm_real]
          _ ≤ _ := by
            rw [pow_two]
            exact mul_le_mul (hHeat _) (hHeat _) (norm_nonneg _) hC
      have hAnon : ‖a‖ ≤ C ^ 2 := (norm_mollified_averagedTest_le φ hε f).trans
        (unitTorusLp_norm_le_of_bound (sq_nonneg C)
          ((ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus) f).mono
            fun x hx ↦ by
              change ‖(ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f) x‖ ≤ C ^ 2
              rw [hx]
              exact hF x))
      have hState := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := candidates)).ae
        (ae_integral_mollified_actual_noise_test W φ hε f)
      have hAE : (fun p : O ↦ ‖Z (z,p)‖ ^ 2) =ᵐ[μ]
          fun p ↦ g ^ 2 * (W.evaluate a p.1) ^ 2 := by
        filter_upwards [hState] with p hp
        change ‖physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • φ.sample W ε p.1)) z‖ ^ 2 = _
        rw [physicalHeatSmoothedKernel_microscopicNoise_real, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          mul_pow, hp]
      have hW : Integrable (fun ω ↦ (W.evaluate a ω) ^ 2) P :=
        (whiteNoise_terminal_memLp_two W a).integrable_sq
      have hJoint : Integrable (fun p : O ↦ g ^ 2 * (W.evaluate a p.1) ^ 2) μ := by
        have h := (hW.mul_prod (integrable_const (1 : ℝ) (μ := candidates))).const_mul (g ^ 2)
        simpa only [μ, physicalScreeningProductLaw, candidates, mul_one] using h
      refine ⟨hJoint.congr hAE.symm, ?_⟩
      rw [integral_congr_ae hAE, integral_const_mul]
      have hProd := integral_prod_mul (μ := P) (ν := candidates) (fun ω ↦ (W.evaluate a ω) ^ 2)
        (fun _ ↦ (1 : ℝ))
      have hInt : (∫ p : O, (W.evaluate a p.1) ^ 2 ∂μ) = ∫ ω, W.evaluate a ω ^ 2 ∂P := by
        simpa [μ, physicalScreeningProductLaw, candidates] using hProd
      have hVariance : (∫ ω, W.evaluate a ω ^ 2 ∂P) = ‖a‖ ^ 2 := by
        simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using W.integral_noise_product a a
      rw [hInt, hVariance, show C ^ 4 = (C ^ 2) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) hAnon 2) (sq_nonneg g)
    apply (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mpr
    let S (z : (UnitTorus × UnitTorus) × O) := ‖Z z‖ ^ 2
    have hS : Measurable S := hZ.norm.pow_const 2
    apply (integrable_prod_iff hS.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z ↦ (hJ z).1, ?_⟩
    have hMeas : AEStronglyMeasurable (fun z ↦ ∫ p, ‖S (z,p)‖ ∂μ) ν :=
      hS.norm.aestronglyMeasurable.integral_prod_right'
    refine (integrable_const (g ^ 2 * C ^ 4)).mono' hMeas (ae_of_all _ fun z ↦ ?_)
    have hSNN (p : O) : ‖S (z,p)‖ = ‖Z (z,p)‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
    rw [integral_congr_ae (ae_of_all _ hSNN), Real.norm_of_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _))]
    exact (hJ z).2

/-- A deterministic bound on the screened effective operator suffices
for the exact mixed diagonal mass, with the original Gaussian coordinate. -/
theorem integral_physicalRelativeMixedVZCumulant_of_effective_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t B ε : ℝ} (ht : 0 < t) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (e : Fin 2 × Bool ≃ Fin 4)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      ‖physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q 0 p‖ ≤ M) :
    let μ := physicalScreeningProductLaw P L q
    let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
    let u := torusOperatorMode 1 (0 : Grid 4)
    (∫ z, physicalRelativeCumulant μ ht V e z) =
      (coupling strength ε : ℂ) * ∫ p, ⟪u, V 0 p u⟫_ℂ * (W.evaluate (torusConstantNoiseTest 1) p.1 : ℂ) ∂μ := by
  intro μ V u
  have hLp := physicalMixedVZOperators_jointMemLp_of_effective_bound ht φ W m τ hm hτ hB hε
    strength counterterm L q hM hBound
  exact integral_physicalRelativeMixedVZCumulant_eq_g_mul_constantMoment ht φ W m τ hm hτ hB hε
    strength counterterm L q e (physicalHeatCumulant_two_integrable_of_memLp ht V hLp)
    (physicalHeatCumulant_two_block_integrable_of_memLp ht V hLp)

/-- The actual screened gap implies the mixed diagonal-mass identity.
The operator bound used to justify it follows from `V = U + U R U`. -/
theorem integral_physicalRelativeMixedVZCumulant_of_positive_gap
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t B ε : ℝ} (ht : 0 < t) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (e : Fin 2 × Bool ≃ Fin 4)
    {c : ℝ} (hc : 0 < c)
    (hGap :
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      ∀ᵐ p ∂physicalScreeningProductLaw P L q, ∀ f : UnitTorusDomain, c * ‖(f : UnitTorusL2)‖ ^ 2 ≤
        (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ (U.operator p) f⟫_ℂ).re) :
    let μ := physicalScreeningProductLaw P L q
    let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
    let u := torusOperatorMode 1 (0 : Grid 4)
    (∫ z, physicalRelativeCumulant μ ht V e z) =
      (coupling strength ε : ℂ) * ∫ p, ⟪u, V 0 p u⟫_ℂ * (W.evaluate (torusConstantNoiseTest 1) p.1 : ℂ) ∂μ := by
  let U := physicalScreeningOnProduct m hm
    (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
  let K := cutoffGreen m τ hm hτ
  let M := U.bound
  have hM : 0 ≤ M := U.bound_nonneg
  refine integral_physicalRelativeMixedVZCumulant_of_effective_bound ht φ W m τ hm hτ hB hε
    strength counterterm L q e (M := M + M * c⁻¹ * M) (by positivity) ?_
  filter_upwards [hGap] with p hp
  let A := U.operator p
  let R := screenedInverse m τ hm hτ A
  have hUnit : IsUnit (1 - A * K) := screenedFactor_isUnit_of_positive_gap hm hτ hc A
    (U.operator_inner_symmetric p) hp
  have hR : ‖R‖ ≤ c⁻¹ := (screenedInverse_of_positive_gap hm hτ hc A
    (U.operator_inner_symmetric p) hp).2
  have hA : ‖A‖ ≤ M := U.operator_norm_le p
  have hEq : effectivePotential K A = A + A * R * A :=
    (screened_resolvent_algebra (Ring.mul_inverse_cancel _ hUnit) (Ring.inverse_mul_cancel _ hUnit)).2.2.2
  change ‖effectivePotential K A‖ ≤ _
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add hA
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hA hR (norm_nonneg _) hM)) hA (norm_nonneg _) (by positivity))))

end
end FixedMass
