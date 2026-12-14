import FixedMass.PhysicalNonlinearCellPairing
import FixedMass.CoreStripCellAssembly

/-! The centred full nonlinear pairing and the sum of the actual
source-cell contributions under a finite periodic partition. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem integrable_tested_physicalNonlinearFlowKernel {t r α : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hα : 2*α < 1) (m : ℝ)
    (V : UnitTorusOperator) (ψ : C(UnitTorus × UnitTorus, ℝ)) :
    Integrable (fun p : UnitTorus × UnitTorus ↦ ψ p*physicalNonlinearFlowKernel ht m r α V p.1 p.2)
      ((volume : Measure UnitTorus).prod volume) := by
  haveI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  let Ac := physicalHeatSmoothedKernel ht V
  let H : UnitTorus × UnitTorus → ℝ := uncurry (physicalNonlinearInnerHeatKernel m r α)
  have hAc : Continuous Ac := continuous_physicalHeatSmoothedKernel ht V
  have hHC : Continuous H := continuous_physicalNonlinearInnerHeatKernel hr hα
  obtain ⟨D,hD⟩ := (isCompact_range hAc.norm).bddAbove
  obtain ⟨B,hB⟩ := (isCompact_range hHC.norm).bddAbove
  let p₀ : UnitTorus × UnitTorus := (0,0)
  have hD₀ : 0 ≤ D := (norm_nonneg (Ac p₀)).trans (hD (mem_range_self p₀))
  have hB₀ : 0 ≤ B := (norm_nonneg (H p₀)).trans (hB (mem_range_self p₀))
  let G (p : UnitTorus × UnitTorus) : (UnitTorus × UnitTorus) × Unit := (p,())
  let Q (p : (UnitTorus × UnitTorus) × Unit) := physicalNonlinearFlowKernel ht m r α V p.1.1 p.1.2
  have hG : Measurable G := measurable_id.prodMk measurable_const
  have hQ : Measurable Q :=
    measurable_physicalNonlinearFlowKernel ht m r α (fun _ : Unit ↦ V) (fun _ ↦ measurable_const)
  change Integrable (fun p ↦ ψ p*(Q ∘ G) p) _
  refine (integrable_const (‖ψ‖*(D*B*D))).mono' (ψ.continuous.measurable.mul (hQ.comp hG)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul (ψ.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
  let A (p : UnitTorus × UnitTorus) := (Ac p).re
  have hA (p : UnitTorus × UnitTorus) : ‖A p‖ ≤ D := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (Ac p)).trans (hD (mem_range_self p))
  have hH (q : UnitTorus × UnitTorus) : ‖H q‖ ≤ B := hB (mem_range_self q)
  exact norm_integral_triple_kernel_le volume A H A (a := D) (b := B) (d := D)
    hD₀ hB₀ p.1 p.2 (fun u ↦ hA (p.1,u)) hH (fun v ↦ hA (v,p.2))

set_option maxHeartbeats 850000 in
theorem sum_physicalNonlinearFlowCellPairing_eq_full {Ω I : Type*} [Fintype I] {t r m α : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hα : 2*α < 1) (V : Ω → UnitTorusOperator)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : I → Set UnitTorus)
    (hS : ∀ i, MeasurableSet (S i)) (hSD : Pairwise (Disjoint on S))
    (hCover : ∀ x, ∃ i, x ∈ S i) (p : Ω) :
    (∑ i, physicalNonlinearFlowCellPairing ht m r α V ψ (S i) p) =
      physicalNonlinearFlowCellPairing ht m r α V ψ univ p := by
  let D (i : I) := S i ×ˢ (univ : Set UnitTorus)
  have hD (i : I) : MeasurableSet (D i) := (hS i).prod MeasurableSet.univ
  have hDD : Pairwise (Disjoint on D) := by
    intro i j hij
    exact disjoint_left.2 fun _ hx hy ↦ disjoint_left.1 (hSD hij) hx.1 hy.1
  have hU : (⋃ i, D i) = univ := eq_univ_iff_forall.mpr fun p ↦ by
    obtain ⟨i,hi⟩ := hCover p.1
    exact mem_iUnion.2 ⟨i,hi,mem_univ _⟩
  have hI := integrable_tested_physicalNonlinearFlowKernel ht hr hα m (V p) ψ
  have hEq := integral_iUnion hD hDD hI.integrableOn
  simpa only [tsum_fintype,hU,Measure.restrict_univ,physicalNonlinearFlowCellPairing,univ_prod_univ,D] using hEq.symm

theorem sum_centered_physicalNonlinearFlowCellPairing_eq_full
    {Ω I : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
    {t r m α : ℝ} (ht : 0 < t) (hr : 0 < r) (hα : 2*α < 1) (V : Ω → UnitTorusOperator)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : I → Set UnitTorus)
    (hS : ∀ i, MeasurableSet (S i)) (hSD : Pairwise (Disjoint on S))
    (hCover : ∀ x, ∃ i, x ∈ S i)
    (hI : ∀ i, Integrable (physicalNonlinearFlowCellPairing ht m r α V ψ (S i)) μ) (p : Ω) :
    (∑ i, centeredKernelStatistic μ (physicalNonlinearFlowCellPairing ht m r α V ψ (S i)) p) =
      centeredKernelStatistic μ (physicalNonlinearFlowCellPairing ht m r α V ψ univ) p := by
  let F (i : I) := physicalNonlinearFlowCellPairing ht m r α V ψ (S i)
  have hFn : (fun p ↦ ∑ i, F i p) = physicalNonlinearFlowCellPairing ht m r α V ψ univ :=
    funext (sum_physicalNonlinearFlowCellPairing_eq_full ht hr hα V ψ S hS hSD hCover)
  simp only [centeredKernelStatistic]
  rw [Finset.sum_sub_distrib,← integral_finset_sum _ (fun i _ ↦ hI i),
    sum_physicalNonlinearFlowCellPairing_eq_full ht hr hα V ψ S hS hSD hCover,hFn]

end FixedMass
