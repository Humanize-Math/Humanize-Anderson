import FixedMass.PhysicalModeLipschitz
import FixedMass.PhysicalTerminalMixedFirstMoment

/-! The diagonal replacement error for the actual fixed Fourier
covariance, with all four endpoint test factors. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalTestedCovarianceDiagonal_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem anchorNorm_factor_le {ell : ℕ} (f : Fin (ell+1) → UnitTorus → ℂ)
    {B : ℝ≥0} (hLip : ∀ i, LipschitzWith B (f i)) (hNorm : ∀ i a, ‖f i a‖ = 1)
    (x : UnitTorus) (z : Fin ell → UnitTorus) :
    ‖(∏ i, f i (x + (Fin.cons (α := fun _ ↦ UnitTorus) 0 z i))) - ∏ i, f i x‖ ≤
      (B : ℝ) * ∑ i : Fin ell, ‖z i‖ := by
  let a (i : Fin (ell+1)) := f i (x + (Fin.cons (α := fun _ ↦ UnitTorus) 0 z i))
  let b (i : Fin (ell+1)) := f i x
  have hProd (s : Finset (Fin (ell+1))) :
      ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i-b i‖ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj hRec =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
      let u := ∏ i ∈ s, a i
      let v := ∏ i ∈ s, b i
      have hU : ‖u‖ = 1 := by simp [u,a,norm_prod,hNorm]
      have hBj : ‖b j‖ = 1 := hNorm _ _
      change ‖a j * u - b j * v‖ ≤ _
      rw [show a j * u - b j * v = (a j-b j)*u + b j*(u-v) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,hU,hBj,mul_one,one_mul]
      exact add_le_add_left hRec ‖a j - b j‖
  refine (hProd Finset.univ).trans ?_
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  have hZ : ‖a 0 - b 0‖ = 0 := by simp [a,b]
  rw [hZ,zero_add]
  apply Finset.sum_le_sum
  intro i _
  simpa only [a,b,Fin.cons_succ,dist_eq_norm,add_sub_cancel_left] using (hLip i.succ).dist_le_mul (x+z i) x

set_option maxHeartbeats 1300000 in
theorem norm_stationary_endpointKernel_test_sub_diagonal_le {ell : ℕ}
    (κ : (Fin (ell+1) → UnitTorus) → ℂ) (hκ : Measurable κ) (hκI : Integrable κ)
    (hSta : ∀ a z, κ ((a + ·) ∘ z) = κ z)
    (hMoment : Integrable (fun z : Fin ell → UnitTorus ↦ ‖κ (Fin.cons 0 z)‖ * ∑ i, ‖z i‖))
    (f : Fin (ell+1) → UnitTorus → ℂ) {B : ℝ≥0}
    (hLip : ∀ i, LipschitzWith B (f i)) (hNorm : ∀ i a, ‖f i a‖ = 1) :
    ‖(∫ z, (∏ i, f i (z i)) * κ z) -
        (∫ z : Fin ell → UnitTorus, κ (Fin.cons 0 z)) * (∫ x, ∏ i, f i x)‖ ≤
      (B : ℝ) * ∫ z : Fin ell → UnitTorus, ‖κ (Fin.cons 0 z)‖ * ∑ i, ‖z i‖ := by
  let ν : Measure UnitTorus := volume
  let η : Measure (Fin ell → UnitTorus) := volume
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ell+1) ↦ UnitTorus) 0
  have hE : MeasurePreserving E.symm := (volume_preserving_piFinSuccAbove (fun _ : Fin (ell+1) ↦ UnitTorus) 0).symm
  have hE' (q : UnitTorus × (Fin ell → UnitTorus)) : E.symm q = Fin.cons q.1 q.2 := by
    simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
  let F (z : Fin (ell+1) → UnitTorus) := (∏ i, f i (z i)) * κ z
  let G (q : UnitTorus × (Fin ell → UnitTorus)) := F (Fin.cons q.1 q.2)
  let H (q : UnitTorus × (Fin ell → UnitTorus)) :=
    (∏ i, f i (q.1 + (Fin.cons (α := fun _ ↦ UnitTorus) 0 q.2 i))) * κ (Fin.cons 0 q.2)
  let J (q : UnitTorus × (Fin ell → UnitTorus)) :=
    (∏ i, f i q.1) * κ (Fin.cons 0 q.2)
  let M (z : Fin ell → UnitTorus) := ‖κ (Fin.cons 0 z)‖ * ∑ i, ‖z i‖
  have hCons : Measurable (fun z : Fin ell → UnitTorus ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z) := by
    refine measurable_pi_lambda _ fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.cons_zero] using (measurable_const : Measurable (fun _ : Fin ell → UnitTorus ↦ (0 : UnitTorus)))
    · simpa only [Fin.cons_succ] using (measurable_pi_apply j : Measurable (fun z : Fin ell → UnitTorus ↦ z j))
  have hShift : MeasurePreserving (fun q : UnitTorus × (Fin ell → UnitTorus) ↦
      (q.1, fun i ↦ q.1 + q.2 i)) (ν.prod η) (ν.prod η) := by
    apply MeasureTheory.MeasurePreserving.skew_product (f := id)
      (g := fun (x : UnitTorus) (z : Fin ell → UnitTorus) i ↦ x + z i)
    · exact MeasurePreserving.id ν
    · exact measurable_pi_lambda _ fun i ↦ measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)
    · refine ae_of_all _ fun x ↦ ?_
      exact (volume_preserving_pi (fun i : Fin ell ↦ measurePreserving_add_left ν x)).map_eq
  have hG : Integrable G (ν.prod η) := by
    have hF : Integrable F := hκI.mono ((Finset.measurable_prod _ fun i _ ↦
      (hLip i).continuous.measurable.comp (measurable_pi_apply i)).mul hκ).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simp only [F,norm_mul,norm_prod,hNorm,Finset.prod_const_one,one_mul,le_rfl])
    have h := (hE.integrable_comp_emb E.symm.measurableEmbedding).2 hF
    change Integrable (fun q ↦ F (E.symm q)) (ν.prod η) at h
    simpa only [G,hE'] using h
  have hGH (q : UnitTorus × (Fin ell → UnitTorus)) :
      G (q.1, fun i ↦ q.1 + q.2 i) = H q := by
    have hp : Fin.cons (α := fun _ ↦ UnitTorus) q.1 (fun i ↦ q.1 + q.2 i) =
        (q.1 + ·) ∘ Fin.cons 0 q.2 := by
      funext i
      exact Fin.cases (by simp) (fun j ↦ by simp) i
    simp only [G,F,H,hp,Function.comp_apply,hSta]
  have hHI : Integrable H (ν.prod η) :=
    ((hShift.integrable_comp hG.aestronglyMeasurable).2 hG).congr (ae_of_all _ hGH)
  have hDomI : Integrable (fun q : UnitTorus × (Fin ell → UnitTorus) ↦ (B : ℝ) * M q.2) (ν.prod η) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := ν)).mul_prod (hMoment.const_mul (B : ℝ))
  have hHJ (q : UnitTorus × (Fin ell → UnitTorus)) : ‖H q-J q‖ ≤ (B : ℝ) * M q.2 := by
    rw [show H q - J q =
      ((∏ i, f i (q.1 + (Fin.cons (α := fun _ ↦ UnitTorus) 0 q.2 i))) - ∏ i, f i q.1) * κ (Fin.cons 0 q.2)
      by dsimp only [H,J]; ring, norm_mul]
    exact (mul_le_mul_of_nonneg_right (anchorNorm_factor_le f hLip hNorm q.1 q.2) (norm_nonneg _)).trans_eq (by
      dsimp only [M]; ring)
  have hJM : Measurable J := (Finset.measurable_prod _ fun i _ ↦
    (hLip i).continuous.measurable.comp measurable_fst).mul (hκ.comp (hCons.comp measurable_snd))
  have hJ : Integrable J (ν.prod η) := by
    have hDiff := hDomI.mono' (hHI.aestronglyMeasurable.sub hJM.aestronglyMeasurable) (ae_of_all _ hHJ)
    exact (hHI.sub hDiff).congr (ae_of_all _ fun q ↦ by simp only [Pi.sub_apply, sub_sub_cancel])
  have hFInt : (∫ z, F z) = ∫ q, H q ∂ν.prod η := by
    rw [← hE.integral_comp']
    have hh := integral_map hShift.measurable.aemeasurable (by
      rw [hShift.map_eq]; exact hG.aestronglyMeasurable)
    rw [hShift.map_eq] at hh
    calc
      _ = ∫ q, G q ∂ν.prod η := integral_congr_ae (ae_of_all _ fun q ↦ by rw [hE'])
      _ = _ := hh.trans (integral_congr_ae (ae_of_all _ hGH))
  change ‖(∫ z, F z) - _‖ ≤ _
  rw [hFInt, mul_comm (∫ z : Fin ell → UnitTorus, κ (Fin.cons 0 z)),
    ← integral_prod_mul, ← integral_sub hHI hJ]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hHI.sub hJ).norm hDomI hHJ).trans_eq ?_)
  letI : IsProbabilityMeasure ν := ⟨by rw [torusVolume4]; norm_num⟩
  rw [integral_const_mul, integral_fun_snd]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, η, M]

def torusCovarianceEndpointTest (k l : Fin 2 → Grid 4) (i : Fin 2 × Bool) (x : UnitTorus) : ℂ :=
  if i.2 then torusOperatorModeFn 1 (l i.1) x else conj (torusOperatorModeFn 1 (k i.1) x)

theorem norm_torusCovarianceEndpointTest (k l : Fin 2 → Grid 4) (i : Fin 2 × Bool) (x : UnitTorus) :
    ‖torusCovarianceEndpointTest k l i x‖ = 1 := by
  rcases i with ⟨i,s⟩
  cases s <;> simp [torusCovarianceEndpointTest,Complex.norm_conj,norm_unitTorusOperatorModeFn]

private theorem torusCovarianceEndpointTest_product (k l : Fin 2 → Grid 4)
    (z : Fin 2 × Bool → UnitTorus) :
    (∏ i : Fin 2, unitTorusModePairWeight (k i) (l i) (z (i,false), z (i,true))) =
      ∏ j, torusCovarianceEndpointTest k l j (z j) := by
  rw [← Finset.univ_product_univ, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  simp [torusCovarianceEndpointTest,unitTorusModePairWeight,mul_comm]

theorem exists_torusCovarianceEndpointTest_lipschitz (k l : Fin 2 → Grid 4) :
    ∃ B : ℝ≥0, ∀ i, LipschitzWith B (torusCovarianceEndpointTest k l i) := by
  have h (i : Fin 2 × Bool) : ∃ B : ℝ≥0, LipschitzWith B (torusCovarianceEndpointTest k l i) := by
    rcases i with ⟨i,s⟩
    cases s
    · obtain ⟨B,hB⟩ := exists_lipschitzWith_torusOperatorModeFn (k i)
      refine ⟨B,LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simpa only [torusCovarianceEndpointTest,Bool.false_eq_true,if_false,dist_eq_norm,← map_sub,Complex.norm_conj]
        using hB.dist_le_mul x y
    · exact exists_lipschitzWith_torusOperatorModeFn (l i)
  choose B hB using h
  refine ⟨∑ j, B j, fun i ↦ (hB i).weaken ?_⟩
  exact Finset.single_le_sum (f := B) (fun _ _ ↦ zero_le _) (Finset.mem_univ _)

def torusCovarianceEndpointLipschitzConstant (k l : Fin 2 → Grid 4) : ℝ≥0 :=
  ∑ j : Fin 2 × Bool, torusOperatorModeLipschitzConstant (if j.2 then l j.1 else k j.1)

theorem torusCovarianceEndpointTest_lipschitz (k l : Fin 2 → Grid 4) (i : Fin 2 × Bool) :
    LipschitzWith (torusCovarianceEndpointLipschitzConstant k l) (torusCovarianceEndpointTest k l i) := by
  let B (i : Fin 2 × Bool) := torusOperatorModeLipschitzConstant (if i.2 then l i.1 else k i.1)
  have h (i : Fin 2 × Bool) : LipschitzWith (B i) (torusCovarianceEndpointTest k l i) := by
    rcases i with ⟨i,s⟩
    cases s
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simpa only [torusCovarianceEndpointTest,Bool.false_eq_true,if_false,dist_eq_norm,← map_sub,Complex.norm_conj,B]
        using (lipschitzWith_torusOperatorModeFn (k i)).dist_le_mul x y
    · exact lipschitzWith_torusOperatorModeFn (l i)
  refine (h i).weaken ?_
  exact Finset.single_le_sum (f := B) (fun _ _ ↦ zero_le _) (Finset.mem_univ _)

set_option maxHeartbeats 1300000 in
theorem norm_physicalModeCovariance_sub_diagonal_le
    (k l : Fin 2 → Grid 4) (e : Fin 2 × Bool ≃ Fin 4) :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {t : ℝ} (ht : 0 < t) (V : Fin 2 → Ω → UnitTorusOperator),
      (∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
        2 (((volume : Measure UnitTorus).prod volume).prod P)) →
      Measurable (physicalHeatCumulant P ht V) →
      Integrable (physicalHeatCumulant P ht V) →
      (∀ a z, physicalHeatCumulant P ht V ((a + ·) ∘ z) = physicalHeatCumulant P ht V z) →
      Integrable (fun z : Fin 3 → UnitTorus ↦ ‖physicalRelativeCumulant P ht V e z‖ * ∑ i, ‖z i‖) →
      ‖(∏ i, conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i)) *
          uvOrderedCumulant P (fun i ω ↦ torusOperatorKernelCoeff (V i ω) (k i) (l i)) -
          (∫ z, physicalRelativeCumulant P ht V e z) *
            (∫ x, ∏ i : Fin 2 × Bool, torusCovarianceEndpointTest k l i x)‖ ≤
        (torusCovarianceEndpointLipschitzConstant k l : ℝ) *
          ∫ z : Fin 3 → UnitTorus, ‖physicalRelativeCumulant P ht V e z‖ * ∑ i, ‖z i‖ := by
  have hB := torusCovarianceEndpointTest_lipschitz k l
  intro Ω _ P _ t ht V hLp hC hI hSta hMoment
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × Bool ↦ UnitTorus) e.symm
  have hE := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × Bool ↦ UnitTorus) e.symm
  have hAt (z : Fin 4 → UnitTorus) : E z = z ∘ e := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 × Bool ↦ UnitTorus) e.symm z (e j)
    simpa only [e.symm_apply_apply, Function.comp_apply] using h
  let κ (z : Fin 4 → UnitTorus) := physicalHeatCumulant P ht V (E z)
  let f (i : Fin 4) := torusCovarianceEndpointTest k l (e.symm i)
  have hκ : Measurable κ := hC.comp E.measurable
  have hκI : Integrable κ := (hE.integrable_comp_emb E.measurableEmbedding).2 hI
  have hκS (a : UnitTorus) (z : Fin 4 → UnitTorus) : κ ((a + ·) ∘ z) = κ z := by
    dsimp only [κ]
    rw [hAt,hAt]
    exact hSta a (z ∘ e)
  have hRel (z : Fin 3 → UnitTorus) : κ (Fin.cons 0 z) = physicalRelativeCumulant P ht V e z := by
    dsimp only [κ,physicalRelativeCumulant]
    rw [hAt]
  have hF (z : Fin 4 → UnitTorus) :
      (∏ i, f i (z i)) = ∏ j, torusCovarianceEndpointTest k l j (E z j) := by
    simp only [f,hAt,Function.comp_apply]
    simpa only [e.apply_symm_apply] using
      e.symm.prod_comp (fun j ↦ torusCovarianceEndpointTest k l j (z (e j)))
  have hDiag (x : UnitTorus) : (∏ i, f i x) = ∏ j, torusCovarianceEndpointTest k l j x :=
    e.symm.prod_comp (fun j ↦ torusCovarianceEndpointTest k l j x)
  have h := norm_stationary_endpointKernel_test_sub_diagonal_le κ hκ hκI hκS
    (by simpa only [hRel] using hMoment) f (fun i ↦ hB (e.symm i))
    (fun i x ↦ norm_torusCovarianceEndpointTest k l (e.symm i) x)
  have hLp' : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
        (Fintype.card (Fin 2)) (((volume : Measure UnitTorus).prod volume).prod P) := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using hLp
  rw [uvOrderedCumulant_physicalHeatMode_eq_tested_integral ht V k l
    (physicalHeatMode_block_integrable_of_memLp ht V k l hLp')]
  simp_rw [hRel,hDiag,hF,← torusCovarianceEndpointTest_product] at h
  have hCompose := hE.integral_comp' (fun z ↦ (∏ i : Fin 2,
    unitTorusModePairWeight (k i) (l i) (z (i,false), z (i,true))) * physicalHeatCumulant P ht V z)
  change (∫ z : Fin 4 → UnitTorus, (∏ i : Fin 2,
    unitTorusModePairWeight (k i) (l i) (E z (i,false), E z (i,true))) * κ z) = _ at hCompose
  rw [hCompose] at h
  have hConst (x : UnitTorus) : (∏ i : Fin 2, unitTorusModePairWeight (k i) (l i) (x,x)) =
      ∏ j, torusCovarianceEndpointTest k l j x :=
    torusCovarianceEndpointTest_product k l (fun _ ↦ x)
  simpa only [hConst] using h

theorem exists_norm_physicalModeCovariance_sub_diagonal_le
    (k l : Fin 2 → Grid 4) (e : Fin 2 × Bool ≃ Fin 4) :
    ∃ B : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {t : ℝ} (ht : 0 < t) (V : Fin 2 → Ω → UnitTorusOperator),
      (∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
        2 (((volume : Measure UnitTorus).prod volume).prod P)) →
      Measurable (physicalHeatCumulant P ht V) →
      Integrable (physicalHeatCumulant P ht V) →
      (∀ a z, physicalHeatCumulant P ht V ((a + ·) ∘ z) = physicalHeatCumulant P ht V z) →
      Integrable (fun z : Fin 3 → UnitTorus ↦ ‖physicalRelativeCumulant P ht V e z‖ * ∑ i, ‖z i‖) →
      ‖(∏ i, conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i)) *
          uvOrderedCumulant P (fun i ω ↦ torusOperatorKernelCoeff (V i ω) (k i) (l i)) -
          (∫ z, physicalRelativeCumulant P ht V e z) *
            (∫ x, ∏ i : Fin 2 × Bool, torusCovarianceEndpointTest k l i x)‖ ≤
        (B : ℝ) * ∫ z : Fin 3 → UnitTorus, ‖physicalRelativeCumulant P ht V e z‖ * ∑ i, ‖z i‖ :=
  ⟨_, fun {Ω} hΩ {P} hP {t} ↦ @norm_physicalModeCovariance_sub_diagonal_le k l e Ω hΩ P hP t⟩

end FixedMass
