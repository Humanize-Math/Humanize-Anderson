import FixedMass.PhysicalHeatCumulantMass
import FixedMass.PhysicalHeatConnector
import FixedMass.RegionalPoissonGaussian
import FixedMass.OrdinaryCumulantFlow

/-! Exact spatial representation of the constant-mode observation of
two actual operators joined by the cutoff heat generator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3000000 in
theorem physicalJoinedOperator_expected_constantMode_eq_spatial {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α M : ℝ} (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2) (s : ℝ) (hM : 0 ≤ M)
    (A B : Ω → UnitTorusOperator)
    (hA : ∀ f, Measurable (fun ω ↦ A ω f)) (hB : ∀ f, Measurable (fun ω ↦ B ω f))
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let H := cutoffHeatLog m hr s
    let K := physicalResidualConnector m α τ
    let e := torusOperatorFourierBasis 1 0
    (∫ ω,kernelPair (A ω * H * B ω) e e ∂P) =
      ∫ x : Fin 2 × Bool → UnitTorus,
        K (x (0,true)-x (1,false)) *
          ∫ ω,physicalHeatSmoothedKernel ht (A ω) (x (0,false),x (0,true)) *
            physicalHeatSmoothedKernel ht (B ω) (x (1,false),x (1,true)) ∂P := by
  intro τ ht H K e
  let T := UnitTorus
  let X := T × T
  let ν : Measure X := (volume : Measure T).prod (volume : Measure T)
  letI : IsProbabilityMeasure (volume : Measure T) := ⟨by rw [torusVolume4]; norm_num⟩
  let A' (z : X) (ω : Ω) := physicalHeatSmoothedKernel ht (A ω) z
  let B' (z : X) (ω : Ω) := physicalHeatSmoothedKernel ht (B ω) z
  let L (z : X) (ω : Ω) := physicalHeatSmoothedKernel ht (A ω*H*B ω) z
  have hAK : Measurable (fun z : X × Ω ↦ A' z.1 z.2) :=
    measurable_physicalHeatKernelField ht A hA
  have hBK : Measurable (fun z : X × Ω ↦ B' z.1 z.2) :=
    measurable_physicalHeatKernelField ht B hB
  have hL (f : UnitTorusL2) : Measurable (fun ω ↦ (A ω*H*B ω) f) := by
    letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
    exact measurable_operator_apply_random A hA (H.measurable.comp (hB f))
  have hLm : Measurable (uncurry L) := by
    change Measurable (fun z : X × Ω ↦ physicalHeatSmoothedKernel ht (A z.2*H*B z.2) z.1)
    exact measurable_physicalHeatKernelField ht (fun ω : Ω ↦ A ω*H*B ω) hL
  obtain ⟨C,hC,hCb⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hLb (ω : Ω) : ‖A ω*H*B ω‖ ≤ M*‖H‖*M :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hAb ω) (norm_nonneg _))) (hBb ω) (norm_nonneg _) (by positivity))
  have hLI : Integrable (uncurry L) (ν.prod P) :=
    (integrable_const (C*(M*‖H‖*M))).mono' hLm.aestronglyMeasurable (.of_forall fun z ↦
      (hCb _ _).trans (mul_le_mul_of_nonneg_left (hLb z.2) hC))
  have hK : Continuous K := by
    unfold K physicalResidualConnector
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (cutoffTime_pos hr s))))
  obtain ⟨D,hD⟩ := (isCompact_range hK.norm).bddAbove
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD (mem_range_self 0))
  let F (z w : X) (ω : Ω) := K (w.1-w.2)*A' (z.1,w.1) ω*B' (w.2,z.2) ω
  have hFm (z : X) : Measurable (uncurry (F z)) := by
    have hma : Measurable (fun p : X × Ω ↦ ((z.1,p.1.1),p.2)) :=
      (measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk measurable_snd
    have hmb : Measurable (fun p : X × Ω ↦ ((p.1.2,z.2),p.2)) :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
    have ha : Measurable (fun p : X × Ω ↦ A' (z.1,p.1.1) p.2) := by
      change Measurable ((fun p : X × Ω ↦ A' p.1 p.2) ∘ fun p : X × Ω ↦ ((z.1,p.1.1),p.2))
      exact hAK.comp hma
    have hb : Measurable (fun p : X × Ω ↦ B' (p.1.2,z.2) p.2) := by
      change Measurable ((fun p : X × Ω ↦ B' p.1 p.2) ∘ fun p : X × Ω ↦ ((p.1.2,z.2),p.2))
      exact hBK.comp hmb
    exact ((hK.measurable.comp ((measurable_fst.sub measurable_snd).comp measurable_fst)).mul ha).mul hb
  have hFI (z : X) : Integrable (uncurry (F z)) (ν.prod P) := by
    refine (integrable_const (D*(C*M)*(C*M))).mono' (hFm z).aestronglyMeasurable (.of_forall fun w ↦ ?_)
    change ‖K (w.1.1-w.1.2)*A' (z.1,w.1.1) w.2*B' (w.1.2,z.2) w.2‖ ≤ _
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (hD (mem_range_self _))
      ((hCb _ _).trans (mul_le_mul_of_nonneg_left (hAb w.2) hC)) (norm_nonneg _) hD₀)
      ((hCb _ _).trans (mul_le_mul_of_nonneg_left (hBb w.2) hC)) (norm_nonneg _) (by positivity)
  have hPoint (z : X) : (∫ ω,L z ω ∂P) =
      ∫ w,K (w.1-w.2)*(∫ ω,A' (z.1,w.1) ω*B' (w.2,z.2) ω ∂P) ∂ν := by
    have hContract (ω : Ω) : L z ω = ∫ w,F z w ω ∂ν := by
      have hh := physicalHeatSmoothedKernel_cutoffHeatLog_contract (m := m) hr hα hα' s
        (A ω) (B ω) z.1 z.2
      have hXa : Continuous (fun w : X ↦ A' (z.1,w.1) ω) :=
        (continuous_physicalHeatSmoothedKernel ht (A ω)).comp (continuous_const.prodMk continuous_fst)
      have hXb : Continuous (fun w : X ↦ B' (w.2,z.2) ω) :=
        (continuous_physicalHeatSmoothedKernel ht (B ω)).comp (continuous_snd.prodMk continuous_const)
      have hFx : Continuous (fun w : X ↦ F z w ω) :=
        ((hK.comp (continuous_fst.sub continuous_snd)).mul hXa).mul hXb
      have hXi : Integrable (fun w : X ↦ F z w ω) ν :=
        hFx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_prod _ hXi]
      change L z ω = _ at hh
      refine hh.trans (integral_congr_ae (.of_forall fun u ↦ ?_))
      exact integral_congr_ae (.of_forall fun v ↦ by
        change A' (z.1,u) ω*K (u-v)*B' (v,z.2) ω = K (u-v)*A' (z.1,u) ω*B' (v,z.2) ω
        ring)
    calc
      _ = ∫ ω,∫ w,F z w ω ∂ν ∂P := integral_congr_ae (.of_forall hContract)
      _ = ∫ w,∫ ω,F z w ω ∂P ∂ν := (integral_integral_swap (hFI z)).symm
      _ = _ := integral_congr_ae (.of_forall fun w ↦ by
        dsimp only [F]
        simp_rw [mul_assoc,integral_const_mul])
  let E := taggedCovarianceEndpointArrayEquiv4 (L := 1)
  have hE := taggedCovarianceEndpointArrayEquiv4_measurePreserving (L := 1)
  let R : X × X ≃ᵐ X × X :=
    { toFun := fun p ↦ ((p.1.1,p.2.1),(p.2.2,p.1.2))
      invFun := fun p ↦ ((p.1.1,p.2.2),(p.1.2,p.2.1))
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl
      measurable_toFun := (((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
      measurable_invFun := (((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))) }
  have hR : MeasurePreserving R (ν.prod ν) (ν.prod ν) :=
    (MeasurePreserving.prod (MeasurePreserving.id ν) (Measure.measurePreserving_swap)).comp
      (measurePreserving_regroup_independent_pairs (volume : Measure T) volume volume volume)
  let J (x : Fin 2 × Bool → T) := K (x (0,true)-x (1,false)) *
    ∫ ω,A' (x (0,false),x (0,true)) ω * B' (x (1,false),x (1,true)) ω ∂P
  let J' (w : X × X) := J (E (R w))
  have hJ' (z w : X) : J' (z,w) =
      K (w.1-w.2)*(∫ ω,A' (z.1,w.1) ω*B' (w.2,z.2) ω ∂P) := rfl
  have hJm : Measurable J' := by
    have hma : Measurable (fun p : (X × X) × Ω ↦ ((p.1.1.1,p.1.2.1),p.2)) :=
      (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)).prodMk measurable_snd
    have hmb : Measurable (fun p : (X × X) × Ω ↦ ((p.1.2.2,p.1.1.2),p.2)) :=
      (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).comp measurable_fst)).prodMk measurable_snd
    have ha : Measurable (fun p : (X × X) × Ω ↦ A' (p.1.1.1,p.1.2.1) p.2) := by
      change Measurable ((fun p : X × Ω ↦ A' p.1 p.2) ∘
        fun p : (X × X) × Ω ↦ ((p.1.1.1,p.1.2.1),p.2))
      exact hAK.comp hma
    have hb : Measurable (fun p : (X × X) × Ω ↦ B' (p.1.2.2,p.1.1.2) p.2) := by
      change Measurable ((fun p : X × Ω ↦ B' p.1 p.2) ∘
        fun p : (X × X) × Ω ↦ ((p.1.2.2,p.1.1.2),p.2))
      exact hBK.comp hmb
    have hh := (ha.mul hb).stronglyMeasurable.integral_prod_right' (ν := P)
    exact (hK.measurable.comp ((measurable_fst.sub measurable_snd).comp measurable_snd)).mul hh.measurable
  have hJI : Integrable J' (ν.prod ν) := by
    refine (integrable_const (D*((C*M)*(C*M)))).mono' hJm.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [hJ' w.1 w.2,norm_mul]
    refine mul_le_mul (hD (mem_range_self _)) ?_ (norm_nonneg _) hD₀
    refine (norm_integral_le_of_norm_le (integrable_const ((C*M)*(C*M))) (.of_forall fun ω ↦ ?_)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul ((hCb _ _).trans (mul_le_mul_of_nonneg_left (hAb ω) hC))
        ((hCb _ _).trans (mul_le_mul_of_nonneg_left (hBb ω) hC)) (norm_nonneg _) (by positivity)
    · rw [integral_const,measureReal_univ_eq_one,one_smul]
  have hE' : MeasurePreserving (R.trans E) (ν.prod ν) volume := hE.comp hR
  change (∫ ω,kernelPair (A ω*H*B ω) e e ∂P) = ∫ x,J x
  calc
    _ = ∫ ω,∫ z,L z ω ∂ν ∂P := integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [L,e]
      rw [integral_physicalHeatSmoothedKernel_eq_constant]
      simp only [kernelPair,torusOperatorFourierBasis_apply])
    _ = ∫ z,∫ ω,L z ω ∂P ∂ν := (integral_integral_swap hLI).symm
    _ = ∫ z : X,∫ w : X,J' (z,w) ∂ν ∂ν := integral_congr_ae (.of_forall fun z ↦ by
      change (∫ ω,L z ω ∂P) = ∫ w : X,J' (z,w) ∂ν
      rw [hPoint z]
      exact integral_congr_ae (.of_forall fun w ↦ (hJ' z w).symm))
    _ = ∫ w,J' w ∂ν.prod ν := (integral_prod J' hJI).symm
    _ = _ := hE'.integral_comp' J

end FixedMass

