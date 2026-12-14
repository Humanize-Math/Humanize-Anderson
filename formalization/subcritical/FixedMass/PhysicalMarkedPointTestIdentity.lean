import FixedMass.PhysicalMarkedResidualTest
import FixedMass.PhysicalMarkedPointFlow
import FixedMass.PhysicalMarkedFlowCellLocality
import FixedMass.PhysicalInitialQuadraticPairing
import FixedMass.RareMarkedWeightedDyadic

/-! Exact identification of the physical resmoothed point source with
the tested marked-cell partition. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalMarked_resmoothed_point_eq_sourceCellPairing
    {Ω : Type*} [MeasurableSpace Ω] {m δ ρ α s r : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hρ : 0 < ρ) (hα : 0 < α) (hα' : 2*α < 1) (hs : 0 < s)
    (U : ScreeningPotentialSection Ω) (ω : Ω)
    (hGap : physicalScreeningGapAt m hm hρ δ (U.operator ω)) (y : UnitTorus) :
    let ht := mul_pos hα (sq_pos_of_pos hρ)
    r^4*(physicalHeatSmoothedKernel (add_pos hs ht) (physicalMarkedFlowOperator hm hρ U ω) (0,y)).re =
      physicalMarkedFlowCellPairing hm hρ hα U (physicalMarkedResidualTest hs r y) univ ω := by
  intro ht
  let D := physicalMarkedFlowOperator hm hρ U ω
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let V := effectivePotential K (U.operator ω)
  let J := effectiveMarked K (U.operator ω)
  let Q (p : UnitTorus × UnitTorus) := torusHeatKernel 1 s (0,p.1)*torusHeatKernel 1 s (y,p.2)*
    physicalHeatSmoothedKernel ht D p
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  have hC₁ : Continuous (fun p : UnitTorus × UnitTorus => torusHeatKernel 1 s (0,p.1)) :=
    (physicalHeatKernelContinuous s hs).continuous.comp (continuous_const.prodMk continuous_fst)
  have hC₂ : Continuous (fun p : UnitTorus × UnitTorus => torusHeatKernel 1 s (y,p.2)) :=
    (physicalHeatKernelContinuous s hs).continuous.comp (continuous_const.prodMk continuous_snd)
  have hQI : Integrable Q μ := ((hC₁.mul hC₂).mul (continuous_physicalHeatSmoothedKernel ht D)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEq : physicalHeatSmoothedKernel (add_pos hs ht) D (0,y) = ∫ p,Q p ∂μ := by
    rw [physicalHeatSmoothedKernel_integral_endpoints hs ht,integral_prod _ hQI]
  have hRe : (∫ p,Q p ∂μ).re = ∫ p,(Q p).re ∂μ := (integral_re hQI).symm
  change r^4*(physicalHeatSmoothedKernel (add_pos hs ht) D (0,y)).re = _
  rw [hEq,hRe,← integral_const_mul]
  simp only [physicalMarkedFlowCellPairing,physicalKernelSourceCellPairing,univ_prod_univ,Measure.restrict_univ]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change r^4*(Q p).re = (physicalMarkedResidualTest hs r y p)*physicalMarkedFlowKernel ht m ρ α V J p.1 p.2
  rw [physicalMarkedFlowKernel_eq_operator_of_gap hm hδ hρ hα hα' U ω hGap p.1 p.2]
  dsimp only [Q,physicalMarkedResidualTest,torusHeatKernel]
  rw [zero_sub,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change _ = (r^4*compactTorusHeat4 1 s (-p.1)*compactTorusHeat4 1 s (y-p.2))*
    (physicalHeatSmoothedKernel ht D p).re
  ring

theorem centered_physicalMarked_resmoothed_point_eq_cells_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} (hN : 0 < N)
    {m δ ρ α s r : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hρ : 0 < ρ) (hα : 0 < α) (hα' : 2*α < 1)
    (hs : 0 < s) (U : ScreeningPotentialSection Ω) (y : UnitTorus)
    (hGap : ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator ω))
    (hRaw : ∀ i, Integrable (physicalMarkedFlowCellPairing hm hρ hα U (physicalMarkedResidualTest hs r y)
      (unitCoarseGridSource N i)) μ) :
    let ht := mul_pos hα (sq_pos_of_pos hρ)
    let raw (i : Fin 4 → Fin N) := physicalMarkedFlowCellPairing hm hρ hα U
      (physicalMarkedResidualTest hs r y) (unitCoarseGridSource N i)
    centeredWeightedCellSum μ (fun _ => 1) raw =ᵐ[μ]
      centeredKernelStatistic μ (fun ω => r^4*(physicalHeatSmoothedKernel (add_pos hs ht)
        (physicalMarkedFlowOperator hm hρ U ω) (0,y)).re) := by
  intro ht raw
  let ψ := physicalMarkedResidualTest hs r y
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let F (p : (UnitTorus × UnitTorus) × Ω) := physicalMarkedFlowKernel ht m ρ α
    (effectivePotential K (U.operator p.2)) (effectiveMarked K (U.operator p.2)) p.1.1 p.1.2
  let X (ω : Ω) := r^4*(physicalHeatSmoothedKernel (add_pos hs ht) (physicalMarkedFlowOperator hm hρ U ω) (0,y)).re
  have hEq : (fun ω => ∑ i,raw i ω) =ᵐ[μ] X := by
    filter_upwards [hGap] with ω hω
    obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN
    have hF : Continuous (fun p => F (p,ω)) := continuous_physicalMarkedFlowKernel_of_gap hm hδ hρ hα hα' U ω hω
    have h := sum_physicalKernelSourceCellPairing_eq_full F ψ (unitCoarseGridSource N)
      (measurableSet_unitCoarseGridSource N) hDis hCover ω hF
    change (∑ i,raw i ω) = _ at h
    exact h.trans (physicalMarked_resmoothed_point_eq_sourceCellPairing hm hδ hρ hα hα' hs U ω hω y).symm
  have hMean : (∑ i,∫ ω,raw i ω ∂μ) = ∫ ω,X ω ∂μ := by
    rw [← integral_finset_sum _ (fun i _ => hRaw i)]
    exact integral_congr_ae hEq
  filter_upwards [hEq] with ω hω
  simp only [centeredWeightedCellSum,centeredKernelStatistic,one_mul,Finset.sum_sub_distrib,hω,hMean,X]

end FixedMass
