import FixedMass.PhysicalMarkedFlowDyadicCells
import FixedMass.PhysicalMarkedPointTestIdentity

/-! The `(ρ/r)^2` pointwise marked-flow gain at a strictly smaller
source radius, with the actual enlarged heat test. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem exists_eLpNorm_physicalMarkedPointFlow_small_radius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {N n : ℕ}, 0 < N →
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r ρ L z₀ : ℝ} [Fact (0 < (1 : ℝ)/ρ)] [Fact (0 < (1 : ℝ)/r)]
      (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hρ : 0 < ρ),
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ρ ≤ r/2 → r ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius), screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
      let V := fun p ↦ effectivePotential K (U.operator p)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (y : UnitTorus) (n₀ : ℝ), 1 ≤ n₀ → ∀ {p : ℕ}, 0 < p →
      let hOut := mul_pos hα (sq_pos_of_pos hr)
      let F (ω : Ω × (Fin n → UnitTorusCandidate)) :=
        r^4*(physicalHeatSmoothedKernel hOut (physicalMarkedFlowOperator hm hρ U ω) (0,y)).re
      eLpNorm (centeredKernelStatistic μ F) p μ ≤ ENNReal.ofReal (B*(ρ/r)^2*Real.sqrt p*
        ((1+n₀)^4*(z₀+1/Real.sqrt L)+Real.exp (-(γ*n₀)))) := by
  obtain ⟨B,γ,hB,hγ,hDyadic⟩ := exists_eLpNorm_physicalMarkedFlow_centered_cells (P := P) hm hδ hα hα' hc hA hz₁ hT
  obtain ⟨H,hH,hTest⟩ := exists_physicalMarkedResidualTest_bound hα hα'
  obtain ⟨B₀,C₁,hB₀,hC₁,hRaw⟩ := exists_integral_screened_physicalMarkedFlowCellPairing_pow_le hm hδ hα hα' hc hA hz₁
  refine ⟨B*H,γ,by positivity,hγ,?_⟩
  intro N n hN φ W Binit ε r ρ L z₀ _ _ hBinit hε hr hρ hL hz₀ hzUpper hρr hrHalf hπ hTime
    hNlo hNhi strength C₀ q hReach μ U hGap ht K V hTail y n₀ hn₀ p hp hOut F
  have hρr' : ρ ≤ r := hρr.trans (half_le_self hr.le)
  have hHalf : ρ ≤ 1/2 := hρr'.trans hrHalf
  let s := α*(r^2-ρ^2)
  have hs : 0 < s := mul_pos hα (sub_pos.mpr
    (pow_lt_pow_left₀ (lt_of_le_of_lt hρr (half_lt_self hr)) hρ.le (by decide)))
  let ψ := physicalMarkedResidualTest hs r y
  have hψ (x z : UnitTorus) : ‖ψ (x,z)‖ ≤ H/r^4*coarsePolynomialWeight r x :=
    hTest hr hρ hrHalf hρr y x z
  have hF (i : Fin 4 → Fin N) : Integrable (physicalMarkedFlowCellPairing hm hρ hα U ψ (unitCoarseGridSource N i)) μ := by
    let W := coarseMeshWeight N r i
    have hW : 0 < W := by dsimp only [W,coarseMeshWeight,coarsePolynomialWeight]; positivity
    let S := unitCoarseGridSource N i
    have hS : MeasurableSet S := measurableSet_unitCoarseGridSource N i
    have hSub : S ⊆ Metric.closedBall (unitCoarseGridCentre N i) (ρ/2) :=
      (unitCoarseGridSource_subset_ball hN i).trans (Metric.closedBall_subset_closedBall
        (div_le_div_of_nonneg_right hNhi (by norm_num)))
    have hVol : (volume : Measure UnitTorus).real S ≤ ρ^4 := by
      have h := unitTorus_measureReal_closedBall_le (unitCoarseGridCentre N i) (show 0 ≤ ρ/2 by positivity)
      exact (measureReal_mono hSub).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using h)
    have hψ' (x : UnitTorus) (hx : x ∈ S) (y : UnitTorus) :
        ‖ψ (x,y)‖ ≤ H/r^4*W :=
      (hψ x y).trans (mul_le_mul_of_nonneg_left (coarsePolynomialWeight_le_coarseMeshWeight hN hr
        (hNhi.trans hρr') i hx) (by positivity))
    let scale := (ρ/r)^4*W
    have hScale : 0 < scale := by dsimp only [scale]; positivity
    let X (ω : Ω × (Fin n → UnitTorusCandidate)) := physicalMarkedFlowCellPairing hm hρ hα U ψ S ω/scale
    have hmX : Measurable X := (measurable_physicalMarkedFlowCellPairing hm hρ hα U ψ S).div_const _
    have hMoment := (hRaw μ hL hz₀ hzUpper hρ hr hHalf hπ hTime U hGap hTail ψ S hS hVol hH.le hW hψ' 1).1
    have hIX : Integrable X μ := (integrable_norm_iff hmX.aestronglyMeasurable).1 (by
      change Integrable (fun ω => |X ω|^1) μ at hMoment
      simpa only [pow_one,Real.norm_eq_abs] using hMoment)
    exact (hIX.const_mul scale).congr (.of_forall fun ω => mul_div_cancel₀ _ hScale.ne')
  have hEq := centered_physicalMarked_resmoothed_point_eq_cells_ae hN hm hδ hρ hα hα' hs U y hGap hF
  have hTimeEq : s+α*ρ^2 = α*r^2 := by dsimp only [s]; ring
  have hX :
      (fun ω => r^4*(physicalHeatSmoothedKernel (add_pos hs ht) (physicalMarkedFlowOperator hm hρ U ω) (0,y)).re) =
        F := by
    funext ω
    rw [physicalHeatSmoothedKernel_congr_time (add_pos hs ht) hOut hTimeEq]
  have hEq' : centeredWeightedCellSum μ (fun _ => 1)
      (fun i => physicalMarkedFlowCellPairing hm hρ hα U ψ (unitCoarseGridSource N i)) =ᵐ[μ]
      centeredKernelStatistic μ F := by
    dsimp only at hEq
    rw [hX] at hEq
    exact hEq
  rw [← eLpNorm_congr_ae hEq']
  have h := hDyadic hN φ W hBinit hε hr hρ hL hz₀ hzUpper hρr' hHalf hπ hTime
    hNlo hNhi strength C₀ q hReach hGap hTail ψ hH hn₀ hψ hp
  simpa only [mul_assoc] using h

end FixedMass
