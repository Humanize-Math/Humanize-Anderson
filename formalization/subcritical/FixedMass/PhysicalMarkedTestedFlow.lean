import FixedMass.PhysicalMarkedFlowRareMesh
import FixedMass.PhysicalNonlinearTestPairing
import FixedMass.PhysicalMarkedPointFTC
import FixedMass.PhysicalMarkedJumpLocality
import FixedMass.PhysicalMarkedMixedClockAtRadius

/-! Residual heat tests express the actual marked cell generator at
one cutoff as the derivative of an operator paired at fixed heat. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal FixedMass InnerProductSpace Interval

noncomputable section
namespace FixedMass

local instance physicalMarkedTestedFlowFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedClockFlowOperator {Ω : Type*} [MeasurableSpace Ω] {m r₀ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (U : ScreeningPotentialSection Ω) (v : ℝ) (ω : Ω) : UnitTorusOperator :=
  let K := cutoffGreenLog m hm r₀ v
  let V := effectivePotential K (U.operator ω)
  let J := effectiveMarked K (U.operator ω)
  J*cutoffHeatLog m hr₀ v*V+V*cutoffHeatLog m hr₀ v*J

set_option maxHeartbeats 2100000 in
theorem measurable_physicalMarkedClockFlowOperator_apply {Ω : Type*} [MeasurableSpace Ω] {m r₀ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (U : ScreeningPotentialSection Ω) (f : UnitTorusL2) :
    Measurable (fun p : ℝ × Ω => physicalMarkedClockFlowOperator hm hr₀ U p.1 p.2 f) := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let K (p : ℝ × Ω) := cutoffGreenLog m hm r₀ p.1
  let V (p : ℝ × Ω) := effectivePotential (K p) (U.operator p.2)
  have hVm (f : UnitTorusL2) : Measurable (fun p ↦ V p f) :=
    measurable_ordinaryEffectivePath_apply_parameter hm hr₀ U.bound_nonneg U.operator U.operator_norm_le U.operator_measurable f
  have hK : Continuous (cutoffGreenLog m hm r₀) := continuous_iff_continuousAt.2
    (fun s => (hasDerivAt_cutoffGreenLog hm hr₀ s).continuousAt)
  have hKm (f : UnitTorusL2) : Measurable (fun p ↦ K p f) :=
    (hK.measurable.comp measurable_fst).apply_continuousLinearMap f
  let J (p : ℝ × Ω) := effectiveMarked (K p) (U.operator p.2)
  have hJm (f : UnitTorusL2) : Measurable (fun p ↦ J p f) := by
    let A (p : ℝ × Ω) := 1+V p*K p
    have hA (g : UnitTorusL2) : Measurable (fun p ↦ A p g) :=
      measurable_const.add (measurable_operator_apply_random V hVm (hKm g))
    exact measurable_operator_apply_random A hA
      (measurable_const.add (measurable_operator_apply_random K hKm (hVm f)))
  have hH : Continuous (cutoffHeatLog m hr₀) := continuous_iff_continuousAt.2 fun v ↦
    (continuousOn_cutoffHeatLog (a := v-1) (b := v+1) hm hr₀).continuousAt
      (Icc_mem_nhds (by linarith : v-1 < v) (by linarith : v < v+1))
  let H (p : ℝ × Ω) := cutoffHeatLog m hr₀ p.1
  have hHm (f : UnitTorusL2) : Measurable (fun p ↦ H p f) :=
    (hH.measurable.comp measurable_fst).apply_continuousLinearMap f
  exact (measurable_operator_apply_random J hJm (measurable_operator_apply_random H hHm (hVm f))).add
    (measurable_operator_apply_random V hVm (measurable_operator_apply_random H hHm (hJm f)))

theorem measurable_physicalMixedHeatTensor_of_measurable_apply
    {Ξ I : Type*} [MeasurableSpace Ξ] [Fintype I] (D : Ξ → UnitTorusOperator)
    (hD : ∀ f, Measurable (fun ω => D ω f)) (a : I → ℝ) (f k : I → C(UnitTorus, ℝ))
    (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    Measurable (fun ω => physicalMixedHeatTensorFunctional a f k s t hs ht (D ω)) := by
  simp_rw [physicalMixedHeatTensorFunctional_apply]
  exact Finset.measurable_sum _ fun i _ =>
    ((Complex.continuous_re.measurable.comp ((innerSL ℂ _).measurable.comp (hD _))).const_mul _)

set_option maxHeartbeats 2200000 in
theorem physicalMarkedFlowCellPairing_tensor_clock_eq
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {m δ r₀ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2)
    (U : ScreeningPotentialSection Ω) (ω : Ω) (v : ℝ)
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*cutoffTime r₀ v ≤ s i) (ht : ∀ i, α*cutoffTime r₀ v ≤ t i) :
    let ρ := r₀*Real.exp v
    let hρ := mul_pos hr₀ (Real.exp_pos v)
    physicalScreeningGapAt m hm hρ δ (U.operator ω) →
    physicalMarkedFlowCellPairing hm hρ hα U (physicalResidualTensorTest a f k s t (α*cutoffTime r₀ v)) univ ω =
      physicalMixedHeatTensorFunctional a f k s t
        (fun i => (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (hs i))
        (fun i => (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (ht i))
        (physicalMarkedClockFlowOperator hm hr₀ U v ω) := by
  intro ρ hρ hGap
  let hθ : 0 < α*ρ^2 := mul_pos hα (sq_pos_of_pos hρ)
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let V := effectivePotential K (U.operator ω)
  let J := effectiveMarked K (U.operator ω)
  let D := physicalMarkedClockFlowOperator hm hr₀ U v ω
  let ψ := physicalResidualTensorTest a f k s t (α*cutoffTime r₀ v)
  have hc : cutoffTime r₀ v = ρ^2 := cutoffTime_eq_logRadius_sq r₀ v
  have hK : cutoffGreenLog m hm r₀ v = K := cutoffGreenLog_eq_of_radius hm hr₀ hρ rfl
  have hD : D = J*cutoffHeatLog m hr₀ v*V+V*cutoffHeatLog m hr₀ v*J := by
    dsimp only [D,physicalMarkedClockFlowOperator,V,J]
    rw [hK]
  have hPoint (x y : UnitTorus) :
      physicalMarkedFlowKernel hθ m ρ α V J x y = (physicalHeatSmoothedKernel hθ D (x,y)).re := by
    rw [hD]
    exact physicalMarkedFlowKernel_eq_operator hρ hr₀ hα hα' v hc V J
      (physicalHeatSmoothedKernel_effectivePotential_real hm hδ hρ hθ U ω hGap)
      (physicalHeatSmoothedKernel_effectiveMarked_real hm hδ hρ hθ U ω hGap) x y
  have hPair : physicalMarkedFlowCellPairing hm hρ hα U ψ univ ω =
      physicalFullKernelCellPairing hθ (fun _ : Ω => D) ψ univ ω := by
    unfold physicalMarkedFlowCellPairing physicalKernelSourceCellPairing physicalFullKernelCellPairing
    apply integral_congr_ae
    exact ae_of_all _ fun p => congrArg (ψ p*·) (hPoint p.1 p.2)
  have hs' (i : I) : α*ρ^2 ≤ s i := by simpa only [hc] using hs i
  have ht' (i : I) : α*ρ^2 ≤ t i := by simpa only [hc] using ht i
  change physicalMarkedFlowCellPairing hm hρ hα U ψ univ ω = _
  rw [hPair,show ψ = physicalResidualTensorTest a f k s t (α*ρ^2) by dsimp only [ψ]; rw [hc],
    physicalFullKernelCellPairing_residualTensor_eq_operator hθ _ a f k s t hs' ht',
    physicalMixedHeatTensorFunctional_apply]

set_option maxHeartbeats 1800000 in
theorem physicalMarkedClockFlow_interval_eq_sub
    {Ω : Type*} [MeasurableSpace Ω] {m δ r₀ a b : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hr₀ : 0 < r₀) (hab : a ≤ b)
    (U : ScreeningPotentialSection Ω) (ω : Ω) (F : UnitTorusOperator →L[ℝ] ℝ)
    (hGap : ∀ v ∈ Icc a b, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ (U.operator ω)) :
    let J (v : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω)
    (∫ v in a..b, F (physicalMarkedClockFlowOperator hm hr₀ U v ω)) = F (J b)-F (J a) := by
  intro J
  have hUnit (v : ℝ) (hv : v ∈ Icc a b) : IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ v) := by
    let r := r₀*Real.exp v
    have hr : 0 < r := mul_pos hr₀ (Real.exp_pos v)
    rw [cutoffGreenLog_eq_of_radius hm hr₀ hr rfl]
    exact screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2) (div_pos hδ (sq_pos_of_pos hr))
      (U.operator ω) (U.operator_inner_symmetric ω) (hGap v hv)
  let V (v : ℝ) := effectivePotential (cutoffGreenLog m hm r₀ v) (U.operator ω)
  have hCv : ContinuousOn V (Icc a b) := fun v hv ↦
    (effective_potential_log_derivative hm hr₀ (hUnit v hv)).continuousAt.continuousWithinAt
  have hCj : ContinuousOn J (Icc a b) := fun v hv ↦
    (effective_marked_log_derivative hm hr₀ (hUnit v hv)).continuousAt.continuousWithinAt
  have hCh := continuousOn_cutoffHeatLog (a := a) (b := b) hm hr₀
  have hCd : ContinuousOn (fun v => physicalMarkedClockFlowOperator hm hr₀ U v ω) (Icc a b) :=
    ((hCj.mul hCh).mul hCv).add ((hCv.mul hCh).mul hCj)
  have hStep : J b-J a = ∫ v in a..b, physicalMarkedClockFlowOperator hm hr₀ U v ω :=
    effective_marked_log_sub_eq_integral hm hr₀ hab (U.operator ω) hUnit
  rw [F.intervalIntegral_comp_comm (hCd.intervalIntegrable_of_Icc hab),← hStep,F.map_sub]

set_option maxHeartbeats 1300000 in
theorem physicalMarkedLastJumpSourceCell_tensor_eq_tested_operator
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {m ρ α : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α) (U₀ U₁ : ScreeningPotentialSection Ω) (ω : Ω)
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*ρ^2 ≤ s i) (ht : ∀ i, α*ρ^2 ≤ t i) :
    let hθ := mul_pos hα (sq_pos_of_pos hρ)
    let Q := physicalMarkedLastJumpKernel hm hρ hθ U₀ U₁
    let J (U : ScreeningPotentialSection Ω) := effectiveMarked (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
    let F := physicalMixedHeatTensorFunctional a f k s t (fun i ↦ hθ.le.trans (hs i)) (fun i ↦ hθ.le.trans (ht i))
    physicalKernelSourceCellPairing (fun p ↦ (Q p).re) (physicalResidualTensorTest a f k s t (α*ρ^2)) univ ω =
      F (J U₁-J U₀) := by
  intro hθ Q J F
  rw [physicalMarkedLastJumpSourceCell_eq_sub]
  change physicalFullKernelCellPairing hθ (fun _ : Ω ↦ J U₁) _ univ ω -
    physicalFullKernelCellPairing hθ (fun _ : Ω ↦ J U₀) _ univ ω = _
  rw [F.map_sub,physicalMixedHeatTensorFunctional_apply,physicalMixedHeatTensorFunctional_apply,
    physicalFullKernelCellPairing_residualTensor_eq_operator hθ _ a f k s t hs ht,
    physicalFullKernelCellPairing_residualTensor_eq_operator hθ _ a f k s t hs ht]

end FixedMass
