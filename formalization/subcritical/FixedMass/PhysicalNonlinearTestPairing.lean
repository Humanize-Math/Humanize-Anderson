import FixedMass.PhysicalNonlinearResidualTests
import FixedMass.PhysicalNonlinearFrozenMoments
import FixedMass.PhysicalJumpSourceCellLocality
import FixedMass.PhysicalFrozenFlowTelescoping

/-! Literal mixed-time tests of the increments of the screened flow. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The same real mixed-time tensor test on every operator in the path. -/
def physicalMixedHeatTensorFunctional {I : Type*} [Fintype I] (a : I → ℝ)
    (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    UnitTorusOperator →L[ℝ] ℝ :=
  ∑ i, a i • Complex.reCLM.comp (((innerSL ℂ (torusFourierHeat (s i) (hs i) (unitCoarseTestL2 (f i)))).comp
    (ContinuousLinearMap.apply ℂ UnitTorusL2 (torusFourierHeat (t i) (ht i) (unitCoarseTestL2 (k i))))).restrictScalars ℝ)

theorem physicalMixedHeatTensorFunctional_apply {I : Type*} [Fintype I] (a : I → ℝ)
    (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (V : UnitTorusOperator) :
    physicalMixedHeatTensorFunctional a f k s t hs ht V =
      ∑ i, a i * (⟪torusFourierHeat (s i) (hs i) (unitCoarseTestL2 (f i)),
        V (torusFourierHeat (t i) (ht i) (unitCoarseTestL2 (k i)))⟫_ℂ).re := by
  simp only [physicalMixedHeatTensorFunctional,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,Complex.reCLM_apply,smul_eq_mul]
  rfl

set_option maxHeartbeats 1300000 in
theorem physicalFrozenNonlinearPairing_residualTensor_eq_tested_operator
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2)
    (U : ScreeningPotentialSection Ω) (ω : Ω) (v : ℝ)
    (hUnit : IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ v))
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*cutoffTime r₀ v ≤ s i) (ht : ∀ i, α*cutoffTime r₀ v ≤ t i) :
    let ψ (p : ℝ × (UnitTorus × UnitTorus)) := physicalResidualTensorTest a f k s t (α*cutoffTime r₀ p.1) p.2
    let V := ordinaryEffectivePath hm r₀ U.operator v ω
    let F := physicalMixedHeatTensorFunctional a f k s t
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (hs i))
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (ht i))
    physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψ univ v ω =
      F (V*cutoffHeatLog m hr₀ v*V) := by
  intro ψ V F
  let ρ := r₀*Real.exp v
  have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos _)
  let hθ : 0 < α*ρ^2 := mul_pos hα (sq_pos_of_pos hρ)
  have hc : cutoffTime r₀ v = ρ^2 := cutoffTime_eq_logRadius_sq r₀ v
  have hGreen : cutoffGreenLog m hm r₀ v = cutoffGreen m (ρ^2) hm (pow_pos hρ 2) := by
    unfold cutoffGreenLog
    rw [hc,cutoffGreenPath_of_pos hm (sq_pos_of_pos hρ)]
  have hInv : IsUnit (1-U.operator ω*cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) := by
    simpa only [hGreen] using hUnit
  have hV : V = effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω) := by
    change effectivePotential (cutoffGreenLog m hm r₀ v) (U.operator ω) = _
    rw [hGreen]
  have hReal (x y : UnitTorus) :
      ((physicalHeatSmoothedKernel hθ V (x,y)).re : ℂ) = physicalHeatSmoothedKernel hθ V (x,y) :=
    physicalHeatSmoothedKernel_real_of_conjugation hθ V
      (hV.symm ▸ effectivePotential_conjugation_commutes hm (pow_pos hρ 2) hInv (U.operator_conjugation_commutes ω)) x y
  let K := V*cutoffHeatLog m hr₀ v*V
  have hPoint (x y : UnitTorus) :
      physicalNonlinearFlowKernel hθ m ρ α V x y = (physicalHeatSmoothedKernel hθ K (x,y)).re :=
    physicalNonlinearFlowKernel_eq_operator hρ hr₀ hα hα' v hc V hReal x y
  have hIntegral : physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψ univ v ω =
    physicalFullKernelCellPairing hθ (fun _ : Ω ↦ K) (physicalResidualTensorTest a f k s t (α*ρ^2)) univ ω := by
    change (∫ p in (univ : Set UnitTorus) ×ˢ univ, ψ (v,p)*physicalNonlinearFlowKernel hθ m ρ α V p.1 p.2
      ∂(volume : Measure UnitTorus).prod volume) = _
    rw [physicalFullKernelCellPairing]
    congr 1
    funext p
    rw [hPoint]
    change physicalResidualTensorTest a f k s t (α*cutoffTime r₀ v) p * _ = _
    rw [hc]
  have hs' (i : I) : α*ρ^2 ≤ s i := by simpa only [hc] using hs i
  have ht' (i : I) : α*ρ^2 ≤ t i := by simpa only [hc] using ht i
  rw [hIntegral,physicalFullKernelCellPairing_residualTensor_eq_operator hθ _ a f k s t hs' ht',physicalMixedHeatTensorFunctional_apply]

set_option maxHeartbeats 1300000 in
theorem physicalOrdinaryLastJumpSourceCell_residualTensor_eq_tested_operator
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {m ρ α : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α) (U₀ U₁ : ScreeningPotentialSection Ω) (ω : Ω)
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*ρ^2 ≤ s i) (ht : ∀ i, α*ρ^2 ≤ t i) :
    let hθ := mul_pos hα (sq_pos_of_pos hρ)
    let Q := physicalOrdinaryLastJumpKernel hm hρ hθ U₀ U₁
    let V (U : ScreeningPotentialSection Ω) := effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
    let F := physicalMixedHeatTensorFunctional a f k s t
      (fun i ↦ hθ.le.trans (hs i)) (fun i ↦ hθ.le.trans (ht i))
    physicalKernelSourceCellPairing (fun p ↦ (Q p).re) (physicalResidualTensorTest a f k s t (α*ρ^2)) univ ω =
      F (V U₁-V U₀) := by
  intro hθ Q V F
  rw [physicalOrdinaryLastJumpSourceCell_eq_sub]
  change physicalFullKernelCellPairing hθ (fun _ : Ω ↦ V U₁) _ univ ω -
    physicalFullKernelCellPairing hθ (fun _ : Ω ↦ V U₀) _ univ ω = _
  rw [F.map_sub,physicalMixedHeatTensorFunctional_apply,physicalMixedHeatTensorFunctional_apply,
    physicalFullKernelCellPairing_residualTensor_eq_operator hθ _ a f k s t hs ht,
    physicalFullKernelCellPairing_residualTensor_eq_operator hθ _ a f k s t hs ht]

end FixedMass
