import FixedMass.PhysicalHeatModePairing
import FixedMass.PhysicalHeatCumulant
import FixedMass.CumulantIndependentSplit
import FixedMass.StationaryKernelWeightedVolume

/-! Exact fixed-mode testing of finite stochastic heat cumulants. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalTestedHeatCumulant_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P]

def heatEndpointPairEquiv (I T : Type*) [MeasurableSpace T] :
    (I → T × T) ≃ᵐ (I × Bool → T) where
  toFun z i := if i.2 then (z i.1).2 else (z i.1).1
  invFun u i := (u (i,false), u (i,true))
  left_inv z := by funext i; rfl
  right_inv u := by funext ⟨i,b⟩; cases b <;> rfl
  measurable_toFun := measurable_pi_lambda _ fun i ↦ by
    rcases i with ⟨i,b⟩
    cases b
    · exact measurable_fst.comp (measurable_pi_apply i)
    · exact measurable_snd.comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_lambda _ fun i ↦
    (measurable_pi_apply (i,false)).prodMk (measurable_pi_apply (i,true))

theorem measurePreserving_heatEndpointPairEquiv {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [SigmaFinite ν] :
    MeasurePreserving (heatEndpointPairEquiv I T)
      (Measure.pi (fun _ : I ↦ ν.prod ν)) (Measure.pi fun _ : I × Bool ↦ ν) := by
  let e := heatEndpointPairEquiv I T
  refine ⟨e.measurable, Eq.symm (Measure.pi_eq (μ := fun _ : I × Bool ↦ ν) fun s hs ↦ ?_)⟩
  rw [Measure.map_apply e.measurable (MeasurableSet.pi countable_univ fun i _ ↦ hs i)]
  have hPre : e ⁻¹' (univ.pi s) = univ.pi (fun i ↦ s (i,false) ×ˢ s (i,true)) := by
    ext z
    simp only [mem_preimage,Set.mem_pi,mem_univ,forall_true_left,mem_prod]
    constructor
    · exact fun h i ↦ ⟨h (i,false),h (i,true)⟩
    · intro h
      rintro ⟨i,b⟩
      cases b
      · exact (h i).1
      · exact (h i).2
  rw [hPre, Measure.pi_pi]
  simp_rw [Measure.prod_prod]
  rw [← Finset.univ_product_univ, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool, mul_comm]

/-- Variation-free rearrangement of the physical endpoint measure. -/
theorem integral_norm_stationary_endpointKernel_eq_relative {ell : ℕ}
    (C : (I × Bool → UnitTorus) → ℂ) (hC : Integrable C)
    (hSta : ∀ a z, C ((a + ·) ∘ z) = C z) (e : I × Bool ≃ Fin (ell + 1)) :
    (∫ z, ‖C z‖) = ∫ z : Fin ell → UnitTorus, ‖C (Fin.cons 0 z ∘ e)‖ := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : I × Bool ↦ UnitTorus) e.symm
  have hE := volume_measurePreserving_piCongrLeft (fun _ : I × Bool ↦ UnitTorus) e.symm
  have hAt (z : Fin (ell + 1) → UnitTorus) : E z = z ∘ e := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I × Bool ↦ UnitTorus) e.symm z (e j)
    simpa only [e.symm_apply_apply, Function.comp_apply] using h
  let F (z : Fin (ell + 1) → UnitTorus) := ‖C (E z)‖
  have hF : Integrable F := (hE.integrable_comp_emb E.measurableEmbedding).2 hC.norm
  have hFSta (a : UnitTorus) (z : Fin (ell + 1) → UnitTorus) :
      F (fun j ↦ a + z j) = F z := by
    dsimp only [F]
    rw [hAt,hAt]
    exact congrArg norm (hSta a (z ∘ e))
  have h := stationaryKernel_anchored_mass_weighted 1 F hF hFSta (fun _ ↦ 1) measurable_const
    (B := 1) (fun _ ↦ by norm_num)
  haveI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  simp only [one_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  rw [← hE.integral_comp']
  change (∫ z, F z) = _
  refine h.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
  dsimp only [F]
  rw [hAt]

def unitTorusModePairWeight (k l : Grid 4) (z : UnitTorus × UnitTorus) : ℂ :=
  conj (torusOperatorModeFn 1 k z.1) * torusOperatorModeFn 1 l z.2

theorem continuous_unitTorusModePairWeight (k l : Grid 4) :
    Continuous (unitTorusModePairWeight k l) :=
  ((Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn k).comp continuous_fst)).mul
    ((continuous_unitTorusOperatorModeFn l).comp continuous_snd))

theorem norm_unitTorusOperatorModeFn (k : Grid 4) (x : UnitTorus) :
    ‖torusOperatorModeFn 1 k x‖ = 1 := by
  have h (i : Fin 4) : ‖fourier (k i) (x i)‖ = 1 := Circle.norm_coe _
  simp only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul, norm_prod,
    h, Finset.prod_const_one]

theorem norm_unitTorusModePairWeight (k l : Grid 4) (z : UnitTorus × UnitTorus) :
    ‖unitTorusModePairWeight k l z‖ = 1 := by
  simp only [unitTorusModePairWeight,norm_mul,Complex.norm_conj,norm_unitTorusOperatorModeFn,mul_one]

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem uvOrderedCumulant_physicalHeatMode_eq_tested_integral {t : ℝ} (ht : 0 < t)
    (V : I → Ω → UnitTorusOperator) (k l : I → Grid 4)
    (hI : ∀ (p : Setoid I) (b : Quotient p), Integrable
      (fun z : (UVDependentBlock p b → UnitTorus × UnitTorus) × Ω ↦
        ∏ i : UVDependentBlock p b,
          unitTorusModePairWeight (k i.1) (l i.1) (z.1 i) * physicalHeatSmoothedKernel ht (V i.1 z.2) (z.1 i))
      ((Measure.pi (fun _ : UVDependentBlock p b ↦ (volume : Measure UnitTorus).prod volume)).prod P)) :
    (∏ i, conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i)) *
      uvOrderedCumulant P (fun i ω ↦ torusOperatorKernelCoeff (V i ω) (k i) (l i)) =
    ∫ z, (∏ i, unitTorusModePairWeight (k i) (l i) (z (i,false), z (i,true))) *
      physicalHeatCumulant P ht V z := by
  let ν : Measure UnitTorus := volume
  let X (i : I) (z : UnitTorus × UnitTorus) (ω : Ω) :=
    unitTorusModePairWeight (k i) (l i) z * physicalHeatSmoothedKernel ht (V i ω) z
  let e := heatEndpointPairEquiv I UnitTorus
  have he : MeasurePreserving e (Measure.pi fun _ : I ↦ ν.prod ν) volume := by
    rw [volume_pi]
    exact measurePreserving_heatEndpointPairEquiv ν
  have h := uvOrderedCumulant_integral_product (P := P)
    (fun _ : I ↦ ν.prod ν) X hI
  simp_rw [show (fun i ω ↦ ∫ z, X i z ω ∂ν.prod ν) = fun i ω ↦
    (conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i)) *
      torusOperatorKernelCoeff (V i ω) (k i) (l i) from
      funext fun i ↦ funext fun ω ↦ integral_physicalHeatSmoothedKernel_modePairing ht _ _ _,
    uvOrderedCumulant_mul_slots] at h
  rw [← h, ← he.integral_comp']
  apply integral_congr_ae
  refine ae_of_all _ fun z ↦ ?_
  change uvOrderedCumulant P (fun i ↦ X i (z i)) =
    (∏ i, unitTorusModePairWeight (k i) (l i) (z i)) * uvOrderedCumulant P
      (fun i ω ↦ physicalHeatSmoothedKernel ht (V i ω) (z i))
  dsimp only [X]
  rw [uvOrderedCumulant_mul_slots]

private theorem measurePreserving_tv_coordinate {J T : Type*} [Fintype J] [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (i : J) :
    MeasurePreserving (fun z : J → T ↦ z i) (Measure.pi (fun _ : J ↦ ν)) ν := by
  classical
  refine ⟨measurable_pi_apply i, ?_⟩
  ext S hS
  let A (j : J) := if j = i then S else univ
  have hPre : (fun z : J → T ↦ z i) ⁻¹' S = pi univ A := by
    ext z
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j; simpa only [A, if_pos rfl] using h
      · simp [A,hj]
    · intro h
      simpa only [A,if_pos rfl] using h i
  rw [Measure.map_apply (measurable_pi_apply i) hS, hPre, Measure.pi_pi,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [A]
  · intro j _ hj
    simp [A,hj]

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem physicalHeatMode_block_integrable_of_memLp {t : ℝ} (ht : 0 < t)
    (V : I → Ω → UnitTorusOperator) (k l : I → Grid 4)
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      (Fintype.card I) (((volume : Measure UnitTorus).prod volume).prod P))
    (p : Setoid I) (b : Quotient p) :
    Integrable (fun z : (UVDependentBlock p b → UnitTorus × UnitTorus) × Ω ↦
      ∏ i : UVDependentBlock p b,
        unitTorusModePairWeight (k i.1) (l i.1) (z.1 i) * physicalHeatSmoothedKernel ht (V i.1 z.2) (z.1 i))
      ((Measure.pi (fun _ : UVDependentBlock p b ↦ (volume : Measure UnitTorus).prod volume)).prod P) := by
  let J := UVDependentBlock p b
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let μ := (Measure.pi fun _ : J ↦ ν).prod P
  let Y (i : I) (z : (UnitTorus × UnitTorus) × Ω) := physicalHeatSmoothedKernel ht (V i z.2) z.1
  let f (i : J) (z : (J → UnitTorus × UnitTorus) × Ω) := (z.1 i,z.2)
  let X (i : J) (z : (J → UnitTorus × UnitTorus) × Ω) :=
    unitTorusModePairWeight (k i.1) (l i.1) (z.1 i) * Y i.1 (f i z)
  letI : Nonempty J := ⟨⟨b.out,Quotient.out_eq b⟩⟩
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((volume : Measure UnitTorus).prod volume))
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((Measure.pi fun _ : J ↦ ν).prod P))
  have hEval (i : J) : MeasurePreserving (f i) μ (ν.prod P) :=
    (measurePreserving_tv_coordinate ν i).prod (MeasurePreserving.id P)
  have hL (i : J) : MemLp (X i) (Fintype.card I) μ := by
    have hY := (hLp i.1).comp_measurePreserving (hEval i)
    have hMeas : Measurable (fun z : (J → UnitTorus × UnitTorus) × Ω ↦
        unitTorusModePairWeight (k i.1) (l i.1) (z.1 i)) :=
      (continuous_unitTorusModePairWeight (k i.1) (l i.1)).measurable.comp
        ((measurable_pi_apply i).comp measurable_fst)
    refine hY.mono (hMeas.aestronglyMeasurable.mul hY.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    simp only [X,Y,Function.comp_apply,norm_mul,norm_unitTorusModePairWeight,one_mul,le_rfl]
  exact integrable_fintype_prod_of_memLp X
    (show Fintype.card J ≤ Fintype.card I from Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hL

theorem norm_uvOrderedCumulant_physicalHeatMode_le_relative {t : ℝ} {ell : ℕ} (ht : 0 < t)
    (V : I → Ω → UnitTorusOperator) (k l : I → Grid 4) (e : I × Bool ≃ Fin (ell + 1))
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      (Fintype.card I) (((volume : Measure UnitTorus).prod volume).prod P))
    (hC : Integrable (physicalHeatCumulant P ht V))
    (hSta : ∀ a z, physicalHeatCumulant P ht V ((a + ·) ∘ z) = physicalHeatCumulant P ht V z) :
    ‖uvOrderedCumulant P (fun i ω ↦ torusOperatorKernelCoeff (V i ω) (k i) (l i))‖ ≤
      ‖(∏ i, conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i))⁻¹‖ *
        ∫ z, ‖physicalRelativeCumulant P ht V e z‖ := by
  let s := ∏ i, conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i)
  let F (z : I × Bool → UnitTorus) :=
    (∏ i, unitTorusModePairWeight (k i) (l i) (z (i,false), z (i,true))) * physicalHeatCumulant P ht V z
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ torusHeatSymbol_pair_ne_zero t (k i) (l i)
  have h := uvOrderedCumulant_physicalHeatMode_eq_tested_integral ht V k l
    (physicalHeatMode_block_integrable_of_memLp ht V k l hLp)
  have hEq : uvOrderedCumulant P (fun i ω ↦ torusOperatorKernelCoeff (V i ω) (k i) (l i)) =
      s⁻¹ * ∫ z, F z := by
    change s * _ = ∫ z, F z at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hAbs (z : I × Bool → UnitTorus) : ‖F z‖ = ‖physicalHeatCumulant P ht V z‖ := by
    simp only [F,norm_mul,norm_prod,norm_unitTorusModePairWeight,Finset.prod_const_one,one_mul]
  rw [hEq,norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm F).trans_eq ?_) (norm_nonneg _)
  exact (integral_congr_ae (ae_of_all _ hAbs)).trans
    (integral_norm_stationary_endpointKernel_eq_relative _ hC hSta e)

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem physicalHeatMode_coeffBlock_integrable_of_memLp {t : ℝ} (ht : 0 < t)
    (V : I → Ω → UnitTorusOperator) (k l : I → Grid 4)
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      (Fintype.card I) (((volume : Measure UnitTorus).prod volume).prod P))
    (p : Setoid I) (b : Quotient p) :
    Integrable (fun ω ↦ ∏ i : UVDependentBlock p b, torusOperatorKernelCoeff (V i.1 ω) (k i.1) (l i.1)) P := by
  let J := UVDependentBlock p b
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let X (i : J) (z : UnitTorus × UnitTorus) (ω : Ω) :=
    unitTorusModePairWeight (k i.1) (l i.1) z * physicalHeatSmoothedKernel ht (V i.1 ω) z
  let c (i : J) := conj (torusHeatSymbol 1 t (k i.1)) * torusHeatSymbol 1 t (l i.1)
  let S := ∏ i, c i
  have hS : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ torusHeatSymbol_pair_ne_zero t (k i.1) (l i.1)
  have hI := (physicalHeatMode_block_integrable_of_memLp ht V k l hLp p b).integral_prod_right
  have h' := hI.const_mul S⁻¹
  refine h'.congr (ae_of_all _ fun ω ↦ ?_)
  letI : MeasureSpace (UnitTorus × UnitTorus) := ⟨ν⟩
  haveI : SigmaFinite (volume : Measure (UnitTorus × UnitTorus)) := inferInstanceAs (SigmaFinite ν)
  have hProd : (∫ z, ∏ i : J, X i (z i) ω ∂Measure.pi (fun _ : J ↦ ν)) =
      ∏ i : J, ∫ z, X i z ω ∂ν := by
    simpa only [volume_pi] using integral_fintype_prod_eq_prod J (fun i z ↦ X i z ω)
  change S⁻¹ * (∫ z, ∏ i : J, X i (z i) ω ∂Measure.pi (fun _ : J ↦ ν)) = _
  rw [hProd]
  have hK (i : J) : (∫ z, X i z ω ∂ν) = c i * torusOperatorKernelCoeff (V i.1 ω) (k i.1) (l i.1) :=
    integral_physicalHeatSmoothedKernel_modePairing ht _ _ _
  simp_rw [hK]
  rw [Finset.prod_mul_distrib, ← mul_assoc, inv_mul_cancel₀ hS, one_mul]

end FixedMass
